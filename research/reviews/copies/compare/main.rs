//! Compares native programs of this version, of the version before and what Lean says.
//!
//!     TROTHCK=.. cargo run --release -- DIR [FILES IN ONE PROGRAM] [notes]
//!
//!     cargo run --release -- gen DIR FIRST COUNT       writes the programs of `gen.rs` as DIR/SEED.troth
//!
//! Reads each DIR/*.troth with lines `// call: FUNCTION CORE-ARGUMENTS`, and each DIR/*.core with DIR/*.calls as `../../native/core.py` writes
//! them. Of each call: the result, with small memory limits the same or `resource`, how often a whole array is shared (`Shared::clone`), how
//! often and how many bytes of elements are copied (`Shared::put`), all bytes that are counted, and the most at once. With `verified` and without,
//! and as `troth build` does it, with only the function that is called. `notes` prints each place that `native::rust` has.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;
use troth::checker::{Checker, Outcome};
use troth::limits::{self, Limits};
use troth::{diag, native};
use troth_core::sexpr;

const LIMITS: Limits = Limits { memory: 4 << 30, time: Duration::from_secs(400) };

const MAIN: &str = r#"
use std::sync::atomic::Ordering::Relaxed;
fn text(r: &Run<Vec<Val>>) -> String {
    let one = |v: &Val| match v {
        Val::Int(n) => format!(" {n}"),
        Val::Arr(ns) => format!(" (arr{})", ns.iter().map(|n| format!(" {n}")).collect::<String>()),
    };
    r.as_ref().map_or_else(|e| e.to_string(), |vs| "done".to_string() + &vs.iter().map(one).collect::<String>())
}
fn main() {
    let run = || for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split_whitespace().collect();
        let args: Vec<Val> = w[2..].iter().map(|w| match w.strip_prefix("a:") {
            None => Val::Int(w.parse().unwrap()),
            Some(ns) => Val::Arr(ns.split(',').filter(|s| !s.is_empty()).map(|n| n.parse().unwrap()).collect()),
        }).collect();
        let call = |limit: usize| {
            for c in [&USED, &CLONES, &COPIES, &COPIED, &TOTAL, &PEAK] { c.store(0, Relaxed); }
            LIMIT.store(limit, Relaxed);
            CALLS[w[0].parse::<usize>().unwrap()](w[1].parse().unwrap(), &args)
        };
        let r = call(1 << 30);
        let counts: Vec<String> = [&CLONES, &COPIES, &COPIED, &TOTAL, &PEAK].map(|c| c.load(Relaxed).to_string()).into();
        let used = USED.load(Relaxed);
        let size = |v: &Val| if let Val::Arr(ns) = v { 16 * ns.len() } else { 0 };
        let results: usize = r.iter().flatten().map(size).sum();
        let first = text(&r);
        let mut notes = if used == results { String::new() } else { format!("counted {used} bytes, not {results}. ") };
        for limit in [0, 7, 40, 100, 300] {
            match text(&call(limit)) {
                again if again == "resource" || again == first => {}
                again => notes += &format!("with {limit} bytes: {again}. "),
            }
        }
        println!("{first}|{}|{notes}", counts.join(" "));
    };
    on_stack(1 << 30, run).unwrap();
}
"#;

fn build(texts: &[String], exe: &Path) -> Result<String, String> {
    let names: String = (0..texts.len()).map(|i| format!("p{i}::call, ")).collect();
    let main = format!("const CALLS: &[fn(usize, &[Val]) -> Run<Vec<Val>>] = &[{names}];\n{MAIN}");
    let mut text = native::program(texts, &main);
    let mut change = |from: &str, to: &str| {
        assert_eq!(text.matches(from).count(), 1, "{from}");
        text = text.replace(from, to);
    };
    let all: String = ["CLONES", "COPIES", "COPIED", "TOTAL", "PEAK"]
        .map(|c| format!("pub static {c}: AtomicUsize = AtomicUsize::new(0);\n"))
        .concat();
    change("static USED", &(all + "pub static USED"));
    change("static LIMIT", "pub static LIMIT");
    change("        Shared(self.0.clone())", "        CLONES.fetch_add(1, Relaxed);\n        Shared(self.0.clone())");
    change(
        "            *a = Rc::new(Arr::copy(a)?);",
        "            COPIES.fetch_add(1, Relaxed);\n            COPIED.fetch_add(size_of_val(&***a), Relaxed);\n            *a = Rc::new(Arr::copy(a)?);",
    );
    change(
        "    USED.store(used, Relaxed);\n    Ok(())",
        "    TOTAL.fetch_add(used - USED.load(Relaxed), Relaxed);\n    PEAK.fetch_max(used, Relaxed);\n    USED.store(used, Relaxed);\n    Ok(())",
    );
    native::compile(&text, &["-Copt-level=1"], LIMITS, exe)
}

/// A core program, and calls: function, arguments as words, what comes out.
struct Case {
    path: PathBuf,
    core: String,
    calls: Vec<(usize, String, String)>,
    notes: Option<usize>,
}

fn read(path: &Path, lean: &Checker, show: bool, count: &mut impl FnMut(&str, usize)) -> Option<Case> {
    if !["core", "troth"].map(AsRef::as_ref).contains(&path.extension()?) {
        return None;
    }
    let src = std::fs::read_to_string(path).unwrap();
    if path.extension()? == "core" {
        let calls = std::fs::read_to_string(path.with_extension("calls")).unwrap();
        let calls = calls.lines().filter_map(|l| match l.split('|').collect::<Vec<_>>()[..] {
            [f, args, want] => Some((f.parse().unwrap(), args.into(), want.into())),
            _ => None,
        });
        return Some(Case { path: path.into(), core: src, calls: calls.collect(), notes: None });
    }
    let Ok(c) = troth::compile(&src) else {
        count("not a program", 1);
        return None;
    };
    let calls: Vec<(usize, String)> = src
        .lines()
        .filter_map(|l| l.strip_prefix("// call: "))
        .map(|l| {
            let (name, args) = l.split_once(' ').unwrap_or((l, ""));
            (c.program.fns.iter().position(|f| f.name == name).unwrap(), args.into())
        })
        .collect();
    let core = lean.core(&c.tree).unwrap();
    let runs = lean.run(&c.tree, &calls, 30_000).unwrap();
    let mut out = vec![];
    for ((f, args), run) in calls.iter().zip(runs) {
        let want = match run.expect("the arguments have the right types").outcome {
            Outcome::Done(text, _) => format!("done {text}"),
            Outcome::Fault(name) => name,
            _ => {
                count("too long", 1);
                continue;
            }
        };
        let word = |v: &sexpr::Sexpr| match v.list() {
            Err(_) => v.to_string(),
            Ok(vs) => "a:".to_string() + &vs[1..].iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","),
        };
        let words: Vec<_> = sexpr::parse(args).unwrap().iter().map(word).collect();
        out.push((*f, words.join(" "), want.trim().to_string()));
    }
    let f = calls.first().map_or(c.program.fns.len() - 1, |c| c.0);
    let (_, notes) = native::rust(&c, native::Entry::Main(f), lean).unwrap();
    assert!(notes.is_sorted_by(|a, b| a.span.start < b.span.start), "{path:?}: notes aren't in order");
    for d in &notes {
        count(&format!("note: {}", d.message.rsplit("because ").next().unwrap()), 1);
        if show {
            let (line, col) = diag::line_col(&src, d.span.start);
            let at = src.lines().nth(line - 1).unwrap();
            println!("{}:{line}:{col}: {}\n    {at}\n    {:>col$}", path.display(), d.message, "^");
        }
    }
    // `rust` is for one function.
    let one = calls.iter().all(|c| c.0 == f);
    Some(Case { path: path.into(), core, calls: out, notes: one.then_some(notes.len()) })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args[1] == "gen" {
        let first: u64 = args[3].parse().unwrap();
        for seed in first..first + args[4].parse::<u64>().unwrap() {
            let (src, calls) = troth::r#gen::generate(seed);
            let Ok(c) = troth::compile(&src) else { continue };
            let mut lines = String::new();
            for (name, args) in calls {
                let f = c.program.fns.iter().find(|f| f.name == name).unwrap();
                let args = troth::interp::core_text(&c.program, args.iter().zip(f.vars.iter().map(|v| &v.ty)));
                lines += &format!("// call: {name} {args}\n");
            }
            std::fs::write(format!("{}/{seed}.troth", args[2]), lines + &src).unwrap();
        }
        return;
    }
    let dir = Path::new(&args[1]);
    let size = args.get(2).and_then(|n| n.parse().ok()).unwrap_or(25);
    let show = args.iter().any(|a| a == "notes");
    let lean = Checker::find().unwrap();
    let mut paths: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    paths.sort();
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut bad = 0;
    let exe = dir.join("program");
    let mut examples: BTreeMap<String, usize> = BTreeMap::new();
    let mut example = |what: &str, text: String| {
        let n = examples.entry(what.into()).or_default();
        *n += 1;
        if *n <= 3 {
            println!("{what}: {text}");
        }
    };
    let mut cases = vec![];
    for path in &paths {
        cases.extend(read(path, &lean, show, &mut |what, n| *counts.entry(what.into()).or_default() += n));
    }
    let mut count = |what: &str, n: usize| *counts.entry(what.into()).or_default() += n;
    for batch in cases.chunks(size) {
        let (mut texts, mut input, mut expected) = (vec![], String::new(), vec![]);
        for case in batch {
            count("programs", 1);
            let mut entries: Vec<usize> = case.calls.iter().map(|c| c.0).collect();
            entries.sort();
            entries.dedup();
            if entries.is_empty() {
                continue;
            }
            for verified in [false, true] {
                let made = native::functions_and_copies(&case.core, &entries, verified);
                let (new, copies) = made.unwrap_or_else(|e| panic!("{:?}: {e}", case.path));
                let old = base::native::functions(&case.core, &entries, verified).unwrap();
                let places = |text: &str| text.matches(".clone()").count();
                assert_eq!(places(&new), copies.len(), "{:?}", case.path);
                if verified {
                    // For reasons.py.
                    let lines: String = copies.iter().map(|(label, why)| format!("{label} {why}\n")).collect();
                    std::fs::write(case.path.with_extension("copies"), lines).unwrap();
                    std::fs::write(case.path.with_extension("lowered"), &case.core).unwrap();
                    if let Some(notes) = case.notes {
                        assert!(notes <= copies.len() && (notes == 0) == copies.is_empty(), "{:?}", case.path);
                    }
                    // The one before also printed what nobody calls, so this isn't the same for all.
                    count("printed differently", (new != old) as usize);
                    count("clones in the text", places(&new));
                    count("clones in the text before", places(&old));
                    count("fewer places", (places(&new) < places(&old)) as usize);
                    if places(&new) > places(&old) {
                        count("more places", 1);
                        example("more places", format!("{:?}: {} -> {}", case.path, places(&old), places(&new)));
                    }
                    count("no clone", (places(&new) == 0) as usize);
                }
                for (f, args, want) in &case.calls {
                    if verified && !want.starts_with("done") {
                        continue;
                    }
                    let f = entries.iter().position(|g| g == f).unwrap();
                    for part in 0..2 {
                        input += &format!("{} {f} {args}\n", texts.len() + part);
                    }
                    expected.push((case, format!("{f} {args}, verified {verified}"), want));
                }
                texts.extend([new, old]);
            }
        }
        if let Err(e) = build(&texts, &exe) {
            println!("doesn't compile: {}", e.lines().take(12).collect::<Vec<_>>().join("\n"));
            for (path, texts) in batch.iter().map(|c| &c.path).zip(texts.chunks(4)) {
                if build(texts, &exe).is_err() {
                    println!("REFUSED {path:?}");
                    bad += 1;
                }
            }
            continue;
        }
        let out = limits::run(&mut Command::new(&exe), "the program", &input, LIMITS).unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let mut lines = text.lines();
        for (case, call, want) in expected {
            let mut one = || lines.next().unwrap_or("no answer|0 0 0 0 0|").split('|').collect::<Vec<_>>();
            let (new, old) = (one(), one());
            count(want.split(' ').next().unwrap(), 1);
            for (which, found) in [("new", &new), ("old", &old)] {
                if found[0] != want || !found[2].is_empty() {
                    bad += 1;
                    count(&format!("WRONG {which}"), 1);
                    example(&format!("WRONG {which}"), format!("{:?} {call}\n  native: {}\n  Lean:   {want}\n  {}", case.path, found[0], found[2]));
                }
            }
            let numbers = |r: &[&str]| r[1].split(' ').map(|n| n.parse().unwrap()).collect::<Vec<usize>>();
            for (i, (n, o)) in numbers(&new).into_iter().zip(numbers(&old)).enumerate() {
                let what = ["clones", "copies", "bytes copied", "bytes in all", "most bytes at once"][i];
                count(&format!("sum of {what}"), n);
                count(&format!("sum of {what} before"), o);
                count(&format!("fewer {what}"), (n < o) as usize);
                if n > o {
                    count(&format!("MORE {what}"), 1);
                    example(&format!("MORE {what}"), format!("{:?} {call}: {o} -> {n}", case.path));
                }
            }
        }
    }
    counts.iter().for_each(|(what, n)| println!("{n:>10} {what}"));
    println!("{bad} wrong or refused");
    std::process::exit((bad > 0) as i32);
}
