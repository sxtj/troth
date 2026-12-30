//! `ghost DIR [BATCH]` runs DIR/NAME.troth with DIR/NAME.calls (`FUNCTION|ARGUMENT|..`) in the Lean semantics and natively, with and without what
//! `unread.rs` leaves out, and compares the results, and the bytes that are counted in all and at most at once.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::time::Duration;
use troth::checker::{Checker, Outcome};
use troth::interp::{core_text, parse_args};
use troth::limits::{self, Limits};
use troth::native;
use troth_core::sexpr::{self, Sexpr};

const LIMITS: Limits = Limits { memory: 3 << 30, time: Duration::from_secs(300) };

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
        let k = w[0].parse::<usize>().unwrap();
        let mut out = vec![];
        for part in [2 * k, 2 * k + 1] {
            [&USED, &TOTAL, &PEAK].map(|n| n.store(0, Relaxed));
            let r = CALLS[part](w[1].parse().unwrap(), &args);
            out.push(format!("{}|{}|{}|{}", text(&r), TOTAL.load(Relaxed), PEAK.load(Relaxed), USED.load(Relaxed)));
        }
        println!("{}", out.join("|"));
    };
    on_stack(1 << 30, run).unwrap();
}
"#;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let size = args.get(2).map_or(20, |n| n.parse().unwrap());
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    files.retain(|p| p.extension().is_some_and(|e| e == "troth"));
    files.sort();
    let lean = Checker::find().unwrap();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let batches: Vec<_> = files.chunks(size).collect();
    let counts = std::sync::Mutex::new(BTreeMap::<String, usize>::new());
    let count = |what: &str, n: usize| *counts.lock().unwrap().entry(what.into()).or_default() += n;
    let worst = std::sync::Mutex::new(Vec::<(usize, usize, String)>::new());
    let work = |t: usize| {
        loop {
            let b = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            let Some(batch) = batches.get(b) else { return };
            let (mut texts, mut input, mut expected) = (vec![], String::new(), vec![]);
            for path in *batch {
                let src = std::fs::read_to_string(path).unwrap();
                let c = match troth::compile(&src) {
                    Ok(c) => c,
                    Err(d) => {
                        println!("{}: {}: {}", path.display(), d[0].code, d[0].message);
                        count("doesn't compile", 1);
                        continue;
                    }
                };
                let lines = std::fs::read_to_string(path.with_extension("calls")).unwrap();
                let calls: Vec<(usize, String)> = lines
                    .lines()
                    .map(|l| {
                        let w: Vec<&str> = l.split('|').collect();
                        let f = c.program.fns.iter().position(|f| f.name == w[0]).unwrap();
                        let args = parse_args(&c.program.fns[f], &w[1..]).unwrap();
                        (f, core_text(&c.program, args.iter().zip(c.program.fns[f].vars.iter().map(|v| &v.ty))))
                    })
                    .collect();
                let runs = match lean.run(&c.tree, &calls, 100_000) {
                    Ok(r) => r,
                    Err(e) => { println!("{}: {e}", path.display()); count("no run", 1); continue; }
                };
                let core = lean.core(&c.tree).unwrap();
                let all: Vec<usize> = (0..c.tree.len()).collect();
                let two: Result<Vec<String>, _> =
                    [false, true].into_iter().map(|v| native::functions(&core, &all, v)).collect();
                let two = match two {
                    Ok(t) => t,
                    Err(e) => { println!("REFUSED by the printer {}: {e}", path.display()); count("REFUSED", 1); continue; }
                };
                count("programs", 1);
                count("total functions", (0..c.tree.len()).filter(|i| c.is_total(*i)).count());
                count("functions", c.tree.len());
                for (what, pattern) in [("calls", "= f"), ("stores", ".put("), ("clones", ".clone()"), ("fills", "::fill("), ("assignments", "\nv")] {
                    for (i, t) in two.iter().enumerate() {
                        let n = t.split("pub fn call").next().unwrap().matches(pattern).count();
                        count(&format!("{what} {}", ["before", "after"][i]), n);
                    }
                }
                let k = texts.len() / 2;
                for ((f, a), run) in calls.iter().zip(runs) {
                    let want = match run.unwrap().outcome {
                        Outcome::Done(t, _) => format!("done {t}"),
                        Outcome::Fault(n) => { count(&format!("fault {n}"), 1); continue }
                        o => { count(&format!("{o:?}"), 1); continue }
                    };
                    let word = |v: &Sexpr| match v {
                        Sexpr::Atom(n) => format!(" {n}"),
                        Sexpr::List(vs) => format!(" a:{}", vs[1..].iter().map(|v| v.to_string()).collect::<Vec<_>>().join(",")),
                    };
                    let words: String = sexpr::parse(a).unwrap().iter().map(word).collect();
                    input += &format!("{k} {f}{words}\n");
                    expected.push((path, want));
                }
                texts.extend(two);
            }
            let names: String = (0..texts.len()).map(|i| format!("p{i}::call, ")).collect();
            let text = native::program(&texts, &format!("const CALLS: &[fn(usize, &[Val]) -> Run<Vec<Val>>] = &[{names}];\n{MAIN}"));
            let (declared, counted) = ("static USED", "    USED.store(used, Relaxed);\n    Ok(())");
            assert_eq!([text.matches(declared).count(), text.matches(counted).count()], [1, 1]);
            let statics = "static TOTAL: AtomicUsize = AtomicUsize::new(0);\npub static PEAK: AtomicUsize = AtomicUsize::new(0);";
            let text = text.replace(declared, &format!("pub {statics}\npub {declared}")).replace(
                counted,
                &format!("    TOTAL.fetch_add(bytes.unwrap(), Relaxed);\n    PEAK.fetch_max(used, Relaxed);\n{counted}"),
            );
            let exe = dir.join(format!("program{t}"));
            if let Err(e) = native::compile(&text, if std::env::var_os("OPT").is_some() { &["-O"] } else { &[] }, LIMITS, &exe) {
                println!("REFUSED by rustc, batch {b}, from {}: {}", batch[0].display(), &e[..e.len().min(1500)]);
                count("REFUSED", 1);
                continue;
            }
            let out = limits::run(&mut Command::new(&exe), "the program", &input, LIMITS).unwrap();
            let text = String::from_utf8(out.stdout).unwrap();
            let mut lines = text.lines();
            for (path, want) in expected {
                let found: Vec<&str> = lines.next().unwrap_or("none|0|0|0|none|0|0|0").split('|').collect();
                count("runs", 1);
                if found[0].trim_end() != want.trim_end() || found[4].trim_end() != want.trim_end() {
                    println!("WRONG {}\n  want {want}\n  before {}\n  after {}", path.display(), found[0], found[4]);
                    count("WRONG", 1);
                }
                let n = |i: usize| found[i].parse::<usize>().unwrap();
                if n(5) > n(1) { count("more bytes in all", 1); }
                if n(5) < n(1) { count("less bytes in all", 1); }
                if n(6) > n(2) {
                    count("more bytes at once", 1);
                    worst.lock().unwrap().push((n(6) * 1000 / n(2).max(1), src_len(path), format!("{}: {} at once, now {}", path.display(), n(2), n(6))));
                }
                if n(6) < n(2) { count("less bytes at once", 1); }
                if n(5) > n(1) { println!("MORE IN ALL {}: {} now {}", path.display(), n(1), n(5)); }
            }
        }
    };
    std::thread::scope(|s| { for t in 0..3 { let work = &work; s.spawn(move || work(t)); } });
    println!("{:#?}", counts.lock().unwrap());
    let mut w = worst.into_inner().unwrap();
    w.sort_by_key(|x| std::cmp::Reverse(x.0));
    w.iter().take(3).for_each(|x| println!("{}", x.2));
    w.sort_by_key(|x| x.1);
    w.iter().take(3).for_each(|x| println!("{}", x.2));
}

fn src_len(p: &Path) -> usize { std::fs::read_to_string(p).unwrap().len() }
