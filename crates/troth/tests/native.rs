//! Native programs against the Lean semantics. `differential.rs` compares the interpreter with Lean on the same random
//! programs, so all three agree.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Duration;
use troth::Compiled;
use troth::checker::{Checker, Outcome};
use troth::diag::line_col;
use troth::interp::{core_text, parse_args};
use troth::limits::{self, Limits};
use troth::native;
use troth_core::sexpr::{self, Sexpr};

/// So that `cargo` checks and formats it, and for the tests of its arithmetic.
#[allow(dead_code)]
#[path = "../src/native_runtime.rs"]
mod runtime;

const FUEL: u64 = 20_000;
const LIMITS: Limits = Limits { memory: 2 << 30, time: Duration::from_secs(300) };
/// For a native program, which ends in a second unless something is wrong.
const SHORT: Limits = Limits { memory: 1 << 30, time: Duration::from_secs(40) };

/// Reads `PROGRAM FUNCTION VALUE..` and prints results or faults as `trothck run` does.
const MAIN: &str = r#"
fn read(word: &str) -> Val {
    let int = |s: &str| s.parse().unwrap();
    match word.strip_prefix('[') {
        None => Val::Int(int(word)),
        Some(items) => Val::Arr(items.trim_end_matches(']').split(',').filter(|s| *s != "").map(int).collect()),
    }
}

fn text(v: &Val) -> String {
    match v {
        Val::Int(n) => n.to_string(),
        Val::Arr(ns) => format!("(arr{})", ns.iter().map(|n| format!(" {n}")).collect::<String>()),
    }
}

fn main() {
    let run = || {
        for line in std::io::stdin().lines() {
            let line = line.unwrap();
            let words: Vec<&str> = line.split(' ').collect();
            let args: Vec<Val> = words[2..].iter().map(|w| read(w)).collect();
            match CALLS[words[0].parse::<usize>().unwrap()](words[1].parse().unwrap(), &args) {
                Ok(vs) => println!("done {}", vs.iter().map(text).collect::<Vec<_>>().join(" ")),
                Err(stop) => println!("{stop}"),
            }
        }
    };
    on_stack(256 << 20, run).unwrap();
}
"#;

/// A place for a program, removed when dropped.
struct Exe(PathBuf);

impl Exe {
    fn new() -> Exe {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        Exe(std::env::temp_dir().join(format!("troth-native-{}-{n}", std::process::id())))
    }
}

impl Drop for Exe {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Many programs in one, because `rustc` takes long to start.
#[derive(Default)]
struct Batch {
    parts: Vec<String>,
    input: String,
    /// What Lean says, and what to print if that is wrong.
    expected: Vec<(String, String)>,
}

impl Batch {
    /// Adds the calls that end in Lean. `calls` have the function and the values as in `trothck run`. Those that return are also made
    /// in a program without what a verified one can leave out.
    fn add(&mut self, lean: &Checker, c: &Compiled, calls: &[(usize, String)], source: &str) {
        let runs = lean.run(&c.tree, calls, FUEL).unwrap_or_else(|e| panic!("{source}: {e}"));
        let core = lean.core(&c.tree).unwrap_or_else(|e| panic!("{source}: {e}"));
        for ((f, args), run) in calls.iter().zip(runs) {
            let expected = match run.expect("the arguments have the right types").outcome {
                Outcome::Done(text, _) => format!("done {text}"),
                Outcome::Fault(name) => name,
                Outcome::Fuel | Outcome::Limit => continue,
            };
            let word = |v: &Sexpr| match v {
                Sexpr::Atom(n) => format!(" {n}"),
                Sexpr::List(vs) => {
                    format!(" [{}]", vs[1..].iter().map(|v| v.to_string()).collect::<Vec<_>>().join(","))
                }
            };
            let words: String = sexpr::parse(args).unwrap().iter().map(word).collect();
            // Nothing faulted or ran forever, so for this run it doesn't matter whether the program is verified.
            let parts = if expected.starts_with("done") { 0..2 } else { 0..1 };
            for part in parts {
                self.input += &format!("{} {f}{words}\n", self.parts.len() + part);
                self.expected
                    .push((expected.clone(), format!("part {part}, function {f} with {args}\n{source}")));
            }
        }
        for verified in [false, true] {
            let made = native::functions_and_copies(&core, &every(c.tree.len()), verified);
            let (part, copies) = made.unwrap_or_else(|e| panic!("{source}: {e}"));
            assert_eq!(part.matches(".clone()").count(), copies.len(), "{source}");
            assert!(copies.iter().all(|copy| copy.0 < c.spans.len()), "{source}");
            self.parts.push(part);
        }
    }

    /// The number of runs that returned and that faulted.
    fn check(&self, options: &[&str]) -> (usize, usize) {
        let calls: String = (0..self.parts.len()).map(|i| format!("p{i}::call, ")).collect();
        let main = format!("const CALLS: &[fn(usize, &[Val]) -> Run<Vec<Val>>] = &[{calls}];\n{MAIN}");
        let exe = Exe::new();
        native::compile(&native::program(&self.parts, &main), options, LIMITS, &exe.0).unwrap();
        let out = limits::run(&mut Command::new(&exe.0), "native", &self.input, SHORT).unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let mut lines = text.lines();
        for (expected, about) in &self.expected {
            let found = lines.next().unwrap_or("no answer");
            assert_eq!(found, expected, "{}\n{about}", String::from_utf8_lossy(&out.stderr));
        }
        assert!(out.status.success() && lines.next().is_none());
        let done = self.expected.iter().filter(|e| e.0.starts_with("done")).count();
        (done, self.expected.len() - done)
    }
}

fn every(n: usize) -> Vec<usize> {
    (0..n).collect()
}

#[test]
fn random_programs() {
    let lean = Checker::find().unwrap();
    let number = |name: &str, default: u64| std::env::var(name).map_or(default, |n| n.parse().unwrap());
    let (first, programs) = (number("FIRST", 0), number("PROGRAMS", 400));
    let options: &[&str] = if std::env::var("OPTIMIZE").is_ok() { &["-O"] } else { &[] };
    let threads = std::thread::available_parallelism().map_or(3, |n| n.get().min(3)) as u64;
    // More at once would take over a gigabyte in `rustc`.
    let size = 20;
    let next = AtomicUsize::new(0);
    let work = |from: u64| {
        let mut batch = Batch::default();
        for seed in first + from..first + programs.min(from + size) {
            let (src, calls) = troth::r#gen::generate(seed);
            // Some are too large. `differential.rs` counts them.
            let Ok(c) = troth::compile(&src) else { continue };
            let calls: Vec<_> = calls
                .into_iter()
                .map(|(name, args)| {
                    let f = c.program.fns.iter().position(|f| f.name == name).unwrap();
                    let vars = c.program.fns[f].vars.iter().map(|v| &v.ty);
                    (f, core_text(&c.program, args.iter().zip(vars)))
                })
                .collect();
            batch.add(&lean, &c, &calls, &format!("seed {seed}\n{src}"));
        }
        batch.check(options)
    };
    let counts: Vec<_> = std::thread::scope(|s| {
        let batches = || {
            let starts = std::iter::repeat_with(|| next.fetch_add(1, Ordering::Relaxed) as u64 * size);
            starts.take_while(|from| *from < programs).map(work).collect::<Vec<_>>()
        };
        let running: Vec<_> = (0..threads).map(|_| s.spawn(batches)).collect();
        running.into_iter().flat_map(|r| r.join().unwrap()).collect()
    });
    let (done, faults) = counts.iter().fold((0, 0), |n, c| (n.0 + c.0, n.1 + c.1));
    println!("{done} returned and {faults} faulted, in {programs} programs from {first} on");
    assert!(done as u64 > programs && faults as u64 > programs / 2);
}

/// The runs in `examples/`, `frontend/` and `tests/run/`, whose results `corpus.rs` compares with Lean and the interpreter.
#[test]
fn programs_with_known_results() {
    let lean = Checker::find().unwrap();
    let mut batch = Batch::default();
    for dir in ["examples", "frontend", "tests/run"] {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(dir);
        for path in std::fs::read_dir(dir).unwrap().map(|entry| entry.unwrap().path()) {
            if path.extension().is_none_or(|e| e != "troth") {
                continue;
            }
            let src = std::fs::read_to_string(&path).unwrap();
            let c = troth::compile(&src).unwrap();
            let call = |line: &str| {
                let mut words = line.split_once(" => ").expect("a result").0.split_whitespace();
                let name = words.next().expect("a function");
                let f = c.program.fns.iter().position(|f| f.name == name).expect(name);
                let args = parse_args(&c.program.fns[f], &words.collect::<Vec<_>>()).expect(line);
                (f, core_text(&c.program, args.iter().zip(c.program.fns[f].vars.iter().map(|v| &v.ty))))
            };
            let calls: Vec<_> = src.lines().filter_map(|l| l.strip_prefix("// run: ")).map(call).collect();
            batch.add(&lean, &c, &calls, &path.display().to_string());
        }
    }
    let (done, faults) = batch.check(&["-O"]);
    println!("{done} returned and {faults} faulted");
    assert!(done > 200 && faults > 50);
}

/// More than the interpreters can run, so nothing to compare with. Without moving arrays, `big` would copy 8 TB, and `looked`
/// 2 TB if a function that only reads one got a copy.
#[test]
fn large_runs() {
    let src = "fn touch(a: &mut [i64], i: u64) { a[i] = a[i] + 1; }
        fn big(n: u64) -> i64 {
            let mut a = [0; n];
            let mut i: u64 = 0;
            while i < n { touch(&mut a, i); i = i + 1; }
            let mut sum = 0;
            i = 0;
            while i < n { sum = sum + a[i]; i = i + 1; }
            sum
        }
        fn set(mut a: [i64], i: u64) -> [i64] { a[i] = 1; a }
        fn assigned(n: u64) -> u64 {
            let mut a = [0; n];
            let mut i: u64 = 0;
            while i < n && i < 300000 { a = through(a, i); i = i + 1; }
            a.len()
        }
        fn through(a: [i64], i: u64) -> [i64] { set(a, i) }
        fn at(a: [i64], i: u64) -> i64 { a[i] }
        fn either(a: [i64], b: [i64], i: u64) -> i64 { if i < 100 { at(b, i) } else { let c = a; at(c, i) } }
        fn looked(n: u64) -> i64 {
            let mut a = [1; n];
            let mut i: u64 = 0;
            let mut sum = 0;
            while i < n && i < 300000 { sum = sum + either(a, a, i); a[i] = 2; i = i + 1; }
            sum
        }
        fn count(a: [i64], i: u64) -> u64 { if i < 10000 { 1 + count(a, i + 1) } else { a.len() } }
        fn counted(n: u64) -> u64 { let a = [0; n]; count(a, 0) }
        fn deep(n: u64) -> u64 { if n == 0 { 0 } else { 1 + deep(n - 1) } }
        fn length(n: u64) -> u64 { let a = [0; n]; a.len() }
        fn again(n: u64) -> u64 { let mut i: u64 = 0; while i < n { i = i + length(100000) / 100000; } i }
        fn keep(n: u64, a: [i64]) -> u64 { if n == 0 { a.len() } else { let mut b = a; b[0] = 1; keep(n - 1, b) + b.len() } }";
    let runs = [
        ("big", "1000000", "done 1000000"),
        // This would copy 720 GB, and the second one doesn't fit twice.
        ("assigned", "300000", "done 300000"),
        ("assigned", "20000000", "done 20000000"),
        ("looked", "1000000", "done 300000"),
        ("looked", "20000000", "done 300000"),
        ("counted", "20000000", "done 20010000"),
        ("deep", "10000", "done 10000"),
        ("deep", "1000000000000", "resource"),
        ("length", "10000000", "done 10000000"),
        // 8 GB, and more bytes than there are addresses.
        ("length", "1000000000", "resource"),
        ("length", "9223372036854775807", "resource"),
        // Memory is given back.
        ("again", "1000", "done 1000"),
        ("keep", "10000 [0]", "done 10001"),
        ("length", "18446744073709551615", "overflow"),
    ];
    let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
    let core = Checker::find().unwrap().core(&c.tree).unwrap();
    let mut batch = Batch {
        parts: vec![native::functions(&core, &every(c.tree.len()), false).unwrap()],
        ..Batch::default()
    };
    for (name, args, expected) in runs {
        let f = c.program.fns.iter().position(|f| f.name == name).unwrap();
        batch.input += &format!("0 {f} {args}\n");
        batch.expected.push((expected.into(), format!("{name} {args}")));
    }
    batch.check(&["-O"]);
    batch.check(&[]);
}

/// Each of these would take minutes or gigabytes if an array that nobody changes were copied, or one whose other owners are done with it.
#[test]
fn copies_that_cost_nothing() {
    let help = "fn get(a: [i64], i: u64) -> i64 { if i < a.len() { a[i] } else { 0 } }
        fn half(i: u64) -> u64 { i / 2 }
        fn add(sum: &mut i64, a: [i64], i: u64) { sum = get(a, i); }
        fn rare(mut a: [i64], c: bool) -> u64 { if c { a[0] = 1; } a.len() }
        fn first(a: [i64], c: bool) -> i64 { let mut b = a; if c { b = [0; 3]; } b[0] }
        fn put(mut a: [i64], i: u64) -> ([i64], u64) { a[i] = 1; (a, a.len()) }
        fn set(mut a: [i64], i: u64) -> [i64] { a[i] = 1; a }
        fn step(was: [i64], a: &mut [i64], i: u64) { let x = get(was, i); a[i] = x; }
        fn look(was: [i64], a: &mut [i64], i: u64) { a[i] = was[i]; }
        fn one(was: [i64], a: &mut [i64], i: u64) { a[i] = was[i]; }
        fn two(was: [i64], a: &mut [i64], i: u64) { one(was, &mut a, i); }
        fn ends(a: &mut [i64], i: u64, x: i64) -> [i64] { a[i] = x; a }
        enum E { None, Some([i64], [i64]) }
        struct S { items: [i64], k: u64 }
        fn below(mut a: [i64], d: u64) -> u64 {
            if d == 0 { a[0] = 1; return 0; }
            let r = below(a, d - 1);
            r + a.len() - a.len()
        }
        fn change(a: &mut [i64], d: u64) -> u64 {
            let before = a;
            if d == 0 { a[0] = 1; return 0; }
            let r = change(&mut a, d - 1);
            r + before.len() - a.len()
        }
        fn done(n: u64, d: u64) -> u64 { let a = [1; n]; let x = get(a, 0); if d == 0 { 0 } else { done(n, d - 1) } }
        fn next(a: [i64]) -> [i64] { let mut b = [1; a.len()]; b[0] = a[0]; b }
        fn stages(a: [i64], d: u64) -> u64 { if d == 0 { return 0; } let b = next(a); stages(b, d - 1) }
        fn turns(a: [i64], d: u64) -> u64 { if d == 0 { return 0; } let b = next(a); other(d - 1, b) }
        fn other(d: u64, a: [i64]) -> u64 { turns(a, d) }
        fn item(x: i64, n: u64, d: u64) -> u64 { if d == 0 { return 0; } let a = [x; n]; item(a[0], n, d - 1) }
        fn arm(n: u64, d: u64) -> u64 { if d == 0 { return 0; } let a = [1; n]; if a[0] == 1 { arm(n, d - 1) } else { a.len() } }
        fn before(n: u64, d: u64) -> u64 {
            let a = [1; n];
            let x = a[0];
            let mut r: u64 = 0;
            if x != 1 || d == 0 { } else { r = before(n, d - 1); }
            r
        }
        fn deep(n: u64) -> u64 {
            let mut a = [1; n];
            let zero = below(a, 1000) + change(&mut a, 1000) + done(n, 1000) + stages(a, 1000) + turns(a, 999)
                + item(1, n, 1000) + arm(n, 1000) + circle(a, 1000) + before(n, 1000);
            zero + a.len()
        }";
    // Before a loop, and in it.
    let loops = [
        ("", "x = get(a, half(i));"),
        ("", "x = get(a, if i > 5 { i - 5 } else { 0 }); a[i] = x;"),
        ("let mut s = [0; 9];", "add(&mut s[i % 9], a, i); a[i] = 1;"),
        ("let e = E::Some(a, a);", "match e { E::None => { } E::Some(b, c) => { x = b[i]; } }"),
        ("let s = S { items: a, k: 1 };", "let t = s; k = t.k;"),
        ("let b = a;", "let c = if i > 9 { a } else { b }; x = c[i];"),
        ("", "k = rare(a, false);"),
        ("", "x = first(a, false);"),
        ("", "a = set(a, a.len() / 2);"),
        ("", "let (b, m) = put(a, i); a = b; k = m;"),
        ("", "let b = a; x = get(b, i); a[i] = 1;"),
        ("", "let before = a; a[i] = 1; prove a.len() == before.len();"),
        ("", "let was = a; step(was, &mut a, i);"),
        ("", "step(a, &mut a, i);"),
        ("", "two(a, &mut a, i);"),
        ("", "let was = a; look(was, &mut a, i);"),
        ("", "let was = a; long0(was, &mut a, i);"),
        ("", "let was = a; a[i] = was[i];"),
        ("", "let was = a; a = ends(&mut a, i, was[i]);"),
        ("", "let b = ends(&mut a, i, 1); a[i] = 2;"),
        // A second owner that only a loop reads, and one that has to be gone before the next round.
        ("", "let b = ends(&mut a, i, 1); let mut j = 0; while j < 2 { x = b[j]; j = j + 1; } a[i] = 2;"),
        ("", "let b = ends(&mut a, i, 1); x = b[i];"),
        ("", "a[i] = 1; let b = a; k = b.len();"),
        ("let c = [0; 1];", "let mut b = a; x = b[i]; b = c; a[i] = 1;"),
        ("", "let b = a; if b[i] == 7 { x = b[0]; } else { a[i] = 1; }"),
        ("", "let b = a; let mut j = 0; while j < 2 { x = b[j]; j = j + 1; } a[i] = 1;"),
        ("let mut last = [0; 1];", "a[i] = 1; last = a; if i + 1 == n { k = last.len(); }"),
    ];
    let mut src = help.to_string();
    // The arrays pass through more functions than the printer has rounds.
    for i in 0..12 {
        let to = |last: &str| if i < 11 { format!("{last}{}", i + 1) } else { last.into() };
        src += &format!(
            "fn long{i}(was: [i64], a: &mut [i64], i: u64) {{ {}(was, &mut a, i); }}
            fn circle{i}(a: [i64], d: u64) -> u64 {{ {}(a, d) }}\n",
            to("long"),
            to("circle"),
        );
    }
    src += "fn long(was: [i64], a: &mut [i64], i: u64) { a[i] = was[i]; }
        fn circle(a: [i64], d: u64) -> u64 { if d == 0 { return 0; } let b = next(a); circle0(b, d - 1) }\n";
    for (i, (before, body)) in loops.iter().enumerate() {
        src += &format!(
            "fn loop{i}(n: u64) -> u64 {{ let mut a = [1; n]; {before}
                let mut i: u64 = 0; let mut x = 0; let mut k: u64 = 0;
                while i < n && i < 300000 {{ {body} i = i + 1; }} a.len() }}\n"
        );
    }
    let c = troth::compile(&src).unwrap_or_else(|d| panic!("{d:?}"));
    let core = Checker::find().unwrap().core(&c.tree).unwrap();
    let mut batch = Batch::default();
    batch.parts.push(native::functions(&core, &every(c.tree.len()), false).unwrap());
    for (f, sig) in
        c.program.fns.iter().enumerate().filter(|f| f.1.name == "deep" || f.1.name.starts_with("loop"))
    {
        batch.input += &format!("0 {f} 1000000\n");
        batch.expected.push(("done 1000000".into(), sig.name.clone()));
    }
    batch.check(&["-O"]);
}

/// Only a constant factor of time, so no other test would notice.
#[test]
fn arrays_that_are_never_copied() {
    let text = |body: &str| {
        let src = format!(
            "fn get(a: [i64], i: u64) -> i64 {{ a[i] }}
            fn main(n: u64) -> u64 {{ let mut a = [1; n]; {body} a[0] = get(a, 1); a.len() }}"
        );
        native::functions(
            &Checker::find().unwrap().core(&troth::compile(&src).unwrap().tree).unwrap(),
            &[1],
            false,
        )
        .unwrap()
    };
    let (never, once) = (text(""), text("let b = a; a[1] = b[0];"));
    assert!(
        never.contains("&'a [i64]") && never.contains("Arr<i64>") && !never.contains("Shared"),
        "{never}"
    );
    assert!(
        once.contains("&'a [i64]") && once.contains("Shared<i64>") && !once.contains("Arr<i64>"),
        "{once}"
    );
}

/// What is there for proofs only is left out of a verified program, and nothing else.
#[test]
fn what_only_proofs_need() {
    let help = "fn lemma(a: [i64], b: [i64]) requires { a.len() == b.len() } { }
        fn count(a: [i64]) -> u64 { let mut i: u64 = 0; while i < a.len() decreases a.len() - i { i = i + 1; } i }
        fn set(a: &mut [i64], x: i64) -> i64 requires { a.len() > 0 } { a[0] = x; x }
        fn partial(n: u64) -> u64 { let mut i = n; while i > 0 { i = i - 1; } i }";
    let lean = Checker::find().unwrap();
    // The statements, how often each function is called in Rust, and whether there is still a copy of an array.
    let cases = [
        ("let b = a; a[0] = 5; lemma(a, b);", [0, 0, 0, 0], false),
        ("let b = a; a[0] = 5; lemma(a, b); x = b[0];", [0, 0, 0, 0], true),
        ("let n = count(a); let m = n + 1; let k = m / 2;", [0, 0, 0, 0], false),
        ("let n = count(a); if n > 1 { x = 4; }", [0, 1, 0, 0], false),
        ("let n = count(a); if n > 1 { let y = n; } else { lemma(a, a); }", [0, 0, 0, 0], false),
        (
            "let n = count(a); let mut y = x; if n > 1 { y = 2; if x > 0 { lemma(a, a); } } x = y;",
            [0, 1, 0, 0],
            false,
        ),
        (
            "let n = count(a); if n > 1 { if x > 5 { return (a, 9); } } else { lemma(a, a); }",
            [0, 1, 0, 0],
            false,
        ),
        (
            "let b = a; a[0] = 5; if b[1] > 0 && b.len() == a.len() { lemma(a, b); prove a.len() == b.len(); }",
            [0; 4],
            false,
        ),
        ("let y = set(&mut a, 7);", [0, 0, 1, 0], false),
        ("let mut b = a; let y = set(&mut b, 7);", [0, 0, 0, 0], false),
        ("let mut b = a; x = set(&mut b, 7);", [0, 0, 1, 0], true),
        ("let y = partial(9);", [0, 0, 0, 1], false),
        ("let mut b = [0; 3]; b[1] = 2; let c = b; b[2] = c[1];", [0, 0, 0, 0], false),
        (
            "let mut b = a; let mut i: u64 = 0; while i < 2 { b[0] = b[1] + 1; b[1] = x; i = i + 1; }",
            [0; 4],
            false,
        ),
        ("let mut y = x; let mut i: u64 = 0; while i < 3 { x = y; y = x + 1; i = i + 1; }", [0; 4], false),
        (
            "let mut b = a; b[0] = 9; while x < 3 invariant { a.len() == b.len() } { a[0] = x; x = x + 1; }",
            [0; 4],
            false,
        ),
        ("if a.len() > 9 { let b = a; lemma(a, b); return (a, 1); }", [0; 4], false),
    ];
    let mut batch = Batch::default();
    for (body, calls, copies) in cases {
        let src =
            format!("{help} fn main(mut a: [i64]) -> ([i64], i64) {{ let mut x: i64 = 1; {body} (a, x) }}");
        let c = troth::compile(&src).unwrap_or_else(|d| panic!("{src}: {d:?}"));
        let text = native::functions(&lean.core(&c.tree).unwrap(), &[4], true).unwrap();
        let main = &text[text.find("fn f4<").unwrap()..text.find("pub fn call").unwrap()];
        for (f, n) in calls.into_iter().enumerate() {
            assert_eq!(main.matches(&format!("= f{f}(")).count(), n, "f{f} in {body}\n{main}");
        }
        assert_eq!(main.contains(".clone()"), copies, "{body}\n{main}");
        batch.add(&lean, &c, &[(4, "(arr 1 2 3)".into())], &src);
    }
    assert_eq!(batch.check(&[]), (2 * cases.len(), 0));
}

/// Where a program copies an array, and why. In each of these, `@` is where a note has to be.
#[test]
fn where_arrays_are_copied() {
    const READ: &str = "it is read again later";
    const KEPT: &str = "it is changed or returned later";
    const TWICE: &str = "it is needed twice here";
    let help = "struct S { items: [i64], n: i64 }
        struct P { x: i64, y: bool }
        enum E { None, Some([i64], i64) }
        fn set(mut a: [i64], x: i64) -> [i64] { a[0] = x; a }
        fn sum(a: [i64], x: i64) -> i64 { a[0] + x }
        fn bump(a: &mut [i64]) -> i64 { a[0] = a[0] + 1; a[0] }
        fn add(a: [i64], x: &mut i64) { x = x + a[0]; }
        fn two(x: i64) -> ([i64], [i64]) { ([x; 2], [x; 2]) }";
    // Another function, the rest of `main`, and the reasons.
    let cases: &[(&str, &str, &[&str])] = &[
        ("", "let mut b = @a; b[0] = 2; a[0] * 10 + b[0]", &[READ]),
        ("", "let b = @a; a[0] = 2; a[0] * 10 + b[0]", &[READ]),
        ("", "let mut s = @S { items: a, n: 1 }; s.items[0] = 2; s.items[0] * 10 + a[0]", &[READ]),
        (
            "",
            "let mut s = S { items: [0; 1], n: 1 }; s.items = @a; s.items[0] = 2; s.items[0] * 10 + a[0]",
            &[READ],
        ),
        (
            "",
            "let s = S { items: a, n: 1 }; let mut b = @s.items; b[0] = 2; b[0] * 10 + s.items[0]",
            &[READ],
        ),
        ("", "let r = two(1); let mut b = @r.0; b[0] = 2; b[0] * 10 + r.0[0]", &[READ]),
        ("", "let b = @set(a, 2); a[0] * 10 + b[0]", &[READ]),
        (
            "fn both(a: [i64]) -> ([i64], [i64]) { @(a, a) }",
            "let r = both(a); r.0[0] * 10 + r.1[0]",
            &[TWICE],
        ),
        (
            "fn take(a: &mut [i64]) -> [i64] { a[0] = 2; @a }",
            "let b = take(&mut a); a[0] * 10 + b[0]",
            &[TWICE],
        ),
        (
            "fn step(was: [i64], a: &mut [i64]) -> i64 { a[0] = 2; was[0] * 10 + a[0] }",
            "@step(a, &mut a)",
            &[TWICE],
        ),
        (
            "",
            "let mut i = 0; let mut x = 0; while i < 3 { let mut b = @a; b[0] = i; x = x * 10 + b[0]; i = i + 1; } x",
            &[READ],
        ),
        (
            "",
            "let e = E::Some(a, 1); let mut x = 0;
            match e { E::None => { } E::Some(b, n) => { let mut c = @b; c[0] = 2; x = c[0] * 10 + b[0] + n; } } x",
            &[READ],
        ),
        // Two arrays in one place.
        (
            "",
            "let p = [P { x: 1, y: true }; 2]; let mut q = @p; q[0] = P { x: 2, y: false };
            if p[0].y && !q[0].y { q[0].x * 10 + p[0].x } else { 0 }",
            &[READ],
        ),
        // A `&mut` parameter goes back to the caller.
        (
            "fn own(a: &mut [i64]) -> i64 { let mut b = @a; b[0] = 2; b[0] }",
            "let x = own(&mut a); x * 10 + a[0]",
            &[KEPT],
        ),
        (
            "fn until(a: &mut [i64], n: i64) -> i64 {
                let mut b = @a; let mut i = 0;
                while i < 9 { if i > n { return b[0]; } b[0] = i; i = i + 1; } b[0] }",
            "let x = until(&mut a, 3); x * 10 + a[0]",
            &[KEPT],
        ),
        ("fn same(a: [i64]) -> ([i64], i64) { let mut b = @a; b[0] = 2; (a, b[0]) }", "let r = same(a); r.0[0] * 10 + r.1", &[KEPT]),
        ("", "let x = a[0]; let b = @a; a[0] = 2; x * 10 + b[0]", &[KEPT]),
        ("", "let x = a[0]; let b = @a; if x > 0 { a[0] = 2; } x * 10 + b[0]", &[KEPT]),
        ("", "let x = a[0]; let b = @a; if x > 5 { a[0] = 2; } else { bump(&mut a); } x * 10 + b[0]", &[READ]),
        // This only looks at its array, but each level makes one for the next, which gets it for good.
        (
            "fn down(a: [i64], n: i64) -> i64 { if n == 0 { a[0] } else { let b = [a[0] + 1; 2]; down(b, n - 1) } }",
            "@down(a, 2) * 10 + a[0]",
            &[READ],
        ),
        // A later argument changes the array.
        ("", "@sum(a, bump(&mut a)) * 10 + a[0]", &[READ]),
        ("", "@sum(a, if a[0] > 0 { a[0] = 5; 1 } else { 2 }) * 10 + a[0]", &[READ]),
        ("", "let b = a; a = @set(a, 3); a[0] * 10 + b[0]", &[READ]),
        ("", "let b = @a; let c = b; a[0] = 2; c[0] * 10 + a[0]", &[READ]),
        ("", "let mut b = @a; let c = @b; b[0] = 2; c[0] * 100 + b[0] * 10 + a[0]", &[READ, READ]),
        (
            "",
            "let mut b = [7; 1]; let mut i = 0; let mut x = 0;
            while i < 3 { x = x * 10 + b[0]; b = @a; a[0] = a[0] + 1; i = i + 1; } x",
            &[READ],
        ),
        (
            "",
            "let mut b = [7; 1]; let mut i = 0; let mut x = 0;
            while i < 3 { x = x * 10 + b[0]; a[0] = a[0] + 1; b = @a; i = i + 1; } x",
            &[READ],
        ),
        (
            "",
            "let mut b = [5; 1]; if a[0] > 0 { b = @a; if a[0] > 1 { return 1; } } a[0] = 3; b[0] * 10 + a[0]",
            &[READ],
        ),
        // It counts as read if the next round reads it, and not if a loop only changes it and a proof looks at it.
        (
            "fn rounds(mut a: [i64]) -> [i64] { let mut i = 0; while i < 3 { let b = @set(a, i); i = i + b[0] + 1; } a[0] = 5; a }",
            "let r = rounds(a); r[0]",
            &[READ],
        ),
        (
            "fn stale(mut a: [i64]) -> [i64] {
                let mut i = 0; while i < 3 { let b = @set(a, i); i = i + b[0] + 1; } a = [9; 3]; a[0] = i; a }",
            "let r = stale(a); r[0] * 10 + r[1]",
            &[READ],
        ),
        (
            "",
            "let x = a[0]; let b = @a; let mut i = 0; while i < 3 { prove a.len() == a.len(); a[0] = i; i = i + 1; } x * 10 + b[0]",
            &[KEPT],
        ),
        // `set(a, 2)` reads it, so the first copy isn't only for what is changed later.
        (
            "",
            "let x = a[0]; let mut b = @a; b[0] = 7; let c = @set(a, 2); a[0] = 4; x * 100 + b[0] * 10 + c[0]",
            &[READ, KEPT],
        ),
        // A loop that always returns, if it runs, and an `assert` in a branch.
        (
            "",
            "let mut b = [5; 1]; let x = a[0]; if x > 0 { b = @a; while x > 5 { return 1; } } a[0] = 2; b[0] * 10 + a[0]",
            &[READ],
        ),
        (
            "",
            "let mut b = [5; 1]; let x = a[0]; b = @a; if x > 0 { assert b[0] == 1; } a[0] = 2; b[0] * 10 + a[0]",
            &[READ],
        ),
        // No copies: a last use, one for a proof, and arrays that are only looked at.
        ("", "let mut b = a; b[0] = 2; b[0]", &[]),
        ("", "let mut b = a; b[0] = b[0] + 1; b[0]", &[]),
        ("", "let b = set(a, 2); b[0]", &[]),
        ("", "let b = a; a[0] = 2; prove a.len() == b.len(); a[0]", &[]),
        ("", "let b = a; sum(b, 1) * 10 + sum(a, 2)", &[]),
        (
            "fn all(a: [i64], i: u64) -> i64 { if i < a.len() { a[i] + all(a, i + 1) } else { 0 } }",
            "all(a, 0) * 10 + a[0]",
            &[],
        ),
        ("", "let mut c = [2; 3]; let t = a; a = c; c = t; a[0] * 10 + c[0]", &[]),
        (
            "",
            "let mut b = [5; 1]; if a[0] > 1 { b = a; if a[0] > 2 { return 1; } else { return 2; } }
            b[0] * 10 + a[0]",
            &[],
        ),
        // Only branches or a loop read the second one.
        (
            "",
            "let b = a; let mut i: u64 = 0; while i < b.len() { i = i + 1; } a[0] * 10 + i as i64",
            &[],
        ),
        ("", "let b = a; let mut x = 0; if a[1] > 0 { x = b[0]; } x * 10 + a[0]", &[]),
        (
            "",
            "let e = E::Some(a, 1);
            let x = match e { E::None => 0, E::Some(b, _) => b[0] };
            let y = match e { E::None => 0, E::Some(b, _) => b[1] };
            x * 10 + y",
            &[],
        ),
        // The lowering puts these in variables because of what comes after them.
        ("", "sum(a, sum(a, 1)) * 10 + a[0]", &[]),
        ("", "sum(a, sum(a, sum(a, 1))) * 10 + a[0]", &[]),
        ("", "a = set(a, sum(a, 1)); a[0]", &[]),
        ("", "sum(a, if a[0] > 0 { sum(a, 3) } else { 2 }) * 10 + a[0]", &[]),
        ("", "let r = (a, sum(a, 1)); r.0[0] * 10 + r.1", &[]),
        ("", "let s = S { items: a, n: sum(a, 1) }; s.items[0] * 10 + s.n", &[]),
        ("", "let mut c = [1; 2]; add(a, &mut c[0]); c[0] * 10 + a[0]", &[]),
        ("fn with(a: [i64]) -> ([i64], i64) { (a, sum(a, 1)) }", "let r = with(a); r.0[0] * 10 + r.1", &[]),
        // Nobody calls these, or only for a proof.
        ("fn unused(a: [i64]) -> ([i64], [i64]) { (a, a) }", "a[0]", &[]),
        ("fn lemma(a: [i64]) { let mut b = a; b[0] = 2; prove a.len() == b.len(); }", "lemma(a); a[0]", &[]),
    ];
    let lean = Checker::find().unwrap();
    let mut batch = Batch::default();
    for (function, rest, reasons) in cases {
        let marked = format!("{help}\n{function}\nfn main() -> i64 {{ let mut a = [1; 3];\n{rest} }}");
        let places = marked.match_indices('@').enumerate().map(|(n, (i, _))| i - n);
        let expected: Vec<_> = places
            .zip(*reasons)
            .map(|(i, why)| (i, format!("this copies an array, because {why}")))
            .collect();
        let src = marked.replace('@', "");
        let c = troth::compile(&src).unwrap_or_else(|d| panic!("{src}: {d:?}"));
        let entry = native::entry(&c.program).unwrap().unwrap();
        let found = native::rust(&c, entry, &lean).unwrap().1;
        let found: Vec<_> = found.into_iter().map(|d| (d.span.start, d.message)).collect();
        assert_eq!(found, expected, "{marked}");
        batch.add(&lean, &c, &[(c.tree.len() - 1, String::new())], &src);
    }
    assert_eq!(batch.check(&[]), (2 * cases.len(), 0));
}

/// The programs of this repository that can be built.
#[test]
fn copies_in_the_repository() {
    let lean = Checker::find().unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let (mut built, mut found) = (0, vec![]);
    for dir in ["examples", "examples/loops", "frontend", "benchmarks/programs", "benchmarks/native"] {
        for path in std::fs::read_dir(root.join(dir)).unwrap().map(|entry| entry.unwrap().path()) {
            if path.extension().is_none_or(|e| e != "troth") {
                continue;
            }
            let src = std::fs::read_to_string(&path).unwrap();
            let c = troth::compile(&src).unwrap();
            let Ok(Some(entry)) = native::entry(&c.program) else { continue };
            built += 1;
            for d in native::rust(&c, entry, &lean).unwrap().1 {
                let (line, _) = line_col(&src, d.span.start);
                let name = path.file_name().unwrap().display();
                found.push(format!("{dir}/{name}:{line}: {}", d.message));
            }
        }
    }
    assert_eq!(built, 20);
    found.sort();
    let notes = [
        "examples/array_ops.troth:125: this copies an array, because it is read again later",
        // A merge reads the old elements while it writes the new ones.
        "examples/merge_sort.troth:20: this copies an array, because it is changed or returned later",
    ];
    assert_eq!(found, notes);
    let (file, exe) = (root.join("examples/array_ops.troth"), Exe::new());
    let (code, out) = troth(&["build", file.to_str().unwrap(), exe.0.to_str().unwrap(), "--no-copies"]);
    assert!(code == Some(1) && out.contains(":125:16: error[array-copied]") && !exe.0.exists(), "{out}");

    // Two functions with an array that only the proof needs.
    let src = std::fs::read_to_string(root.join("research/models/permutation/shift.troth")).unwrap();
    let core = lean.core(&troth::compile(&src).unwrap().tree).unwrap();
    let copies = |verified| native::functions_and_copies(&core, &[0, 1], verified).unwrap().1.len();
    assert_eq!((copies(true), copies(false)), (0, 2));
}

/// What `Semantics.lean` allows and the lowering never prints.
#[test]
fn core_by_hand() {
    let core = "(program
        (fn narrow (params (0 (int 0 18446744073709551615))) (locals) (rets (1 (int 0 9))) (req true) (ens true) (dec 0 0)
            (ret 0 ((add 0 9 (var 0) 2))))
        (fn fill (params (0 (int 0 9))) (locals (2 (arr 0 9))) (rets (1 (arr 0 9))) (req true) (ens true) (dec 0 0)
            (seq (fill 0 2 (div 0 9 1 (var 0)) (sub 0 9 (var 0) 1)) (ret 0 ((var 2)))))
        (fn falls (params (0 (int 0 9))) (locals) (rets (1 (int 0 9))) (req true) (ens true) (dec 0 0) (skip))
        (fn next (params (0 (arr 0 9)) (1 (arr 0 9))) (locals) (rets (2 (arr 0 9))) (req true) (ens true) (dec 0 0)
            (seq (store 0 1 0 (add 0 9 (idx (var 0) 0) 1)) (ret 0 ((var 1)))))
        (fn twice (params (0 (arr 0 9))) (locals) (rets (1 (arr 0 9)) (2 (arr 0 9))) (req true) (ens true) (dec 0 0)
            (seq (call 0 (0) 3 ((var 0) (var 0))) (ret 0 ((var 0) (var 0)))))
        (fn joined (params (0 (arr 0 9)) (1 (arr 0 9))) (locals (3 (arr 0 9)) (4 (int 0 9))) (rets (2 (int 0 9)))
            (req true) (ens true) (dec 0 0)
            (seq (assign 0 4 (cast 0 9 (len (var 3)))) (seq (assign 0 3 (var 1)) (seq (assign 0 0 (var 3))
                (ret 0 ((add 0 9 (var 4) (idx (var 0) 0))))))))
        (fn first (params (0 (arr 0 9)) (1 (int 0 9))) (locals) (rets (2 (arr 0 9)) (3 (int 0 9)) (4 (int 0 9)))
            (req true) (ens true) (dec 0 0) (ret 0 ((var 0) (div 0 9 1 (var 1)) (idx (var 0) (var 1)))))
        (fn again (params (0 (arr 0 9))) (locals (2 (arr 0 9)) (3 (arr 0 9))) (rets (1 (arr 0 9)) (4 (arr 0 9)))
            (req true) (ens true) (dec 0 0)
            (seq (assign 0 2 (var 0)) (seq (assign 0 3 (var 2)) (seq (fill 0 2 5 1) (ret 0 ((var 3) (var 2))))))))";
    let runs = [
        ("0 0 7", "done 9"),
        ("0 0 18446744073709551615", "overflow"),
        ("0 1 0", "div-zero"),
        ("0 1 3", "done (arr 0 0)"),
        ("0 2 0", "no-return"),
        // One array as an argument that is borrowed and as one that is changed, and references assigned to parameters.
        ("0 4 [3,7]", "done (arr 4 7) (arr 4 7)"),
        ("0 5 [1] [2]", "done 2"),
        ("0 5 [1] []", "bounds"),
        // The array is moved, so both integers come before it, and the division before the element.
        ("0 6 [3,7] 1", "done (arr 3 7) 1 7"),
        ("0 6 [] 0", "div-zero"),
        ("0 6 [] 1", "bounds"),
        // The second variable has to have the array from before.
        ("0 7 [3,7]", "done (arr 3 7) (arr 5)"),
    ];
    let mut batch =
        Batch { parts: vec![native::functions(core, &every(8), false).unwrap()], ..Batch::default() };
    for (line, expected) in runs {
        batch.input += &format!("{line}\n");
        batch.expected.push((expected.into(), line.into()));
    }
    batch.check(&[]);
}

fn troth(args: &[&str]) -> (Option<i32>, String) {
    output(Command::new(env!("CARGO_BIN_EXE_troth")).args(args))
}

fn output(command: &mut Command) -> (Option<i32>, String) {
    let out = command.output().unwrap();
    (out.status.code(), String::from_utf8([out.stdout, out.stderr].concat()).unwrap())
}

/// `troth build`, and what the program does with its arguments.
#[test]
fn build() {
    let (src, exe) = (Exe::new(), Exe::new());
    let (src, exe) = (src.0.to_str().unwrap(), exe.0.to_str().unwrap());
    let _files = [Exe(src.into()), Exe(exe.into())];
    let build = |text: &str| {
        std::fs::write(src, text).unwrap();
        troth(&["build", src, exe])
    };
    let refused = [
        ("fn main() { assert false; }", 1, "error[assert]"),
        ("fn main() -> { }", 1, "error["),
        ("fn f() { }", 2, "no function `main`"),
        ("fn main(n: u8) requires { n > 1 } { }", 1, ":1:27: error[native-requires]"),
    ];
    for (text, code, message) in refused {
        let (found, out) = build(text);
        assert!(found == Some(code) && out.contains(message) && !Path::new(exe).exists(), "{text}\n{out}");
    }
    let (code, out) = troth(&["build", src, src]);
    assert!(code == Some(2) && out.contains("would be lost") && Path::new(src).exists(), "{out}");
    let (code, out) = troth(&["build", src, "other.troth"]);
    assert!(code == Some(2) && out.contains("would be lost"), "{out}");

    let deep = |n: usize| {
        let types: String = (1..n).map(|i| format!("struct S{i} {{ x: S{}, y: u8 }} ", i - 1)).collect();
        let value =
            (0..n).rev().map(|i| format!("S{i} {{ x: ")).collect::<String>() + "1" + &", y: 2 }".repeat(n);
        format!("struct S0 {{ x: u8, y: u8 }} {types} fn main() -> S{} {{ {value} }}", n - 1)
    };
    let arrays_of_structs =
        "struct N { } struct P { n: N, x: (i64, bool), y: u8 } enum E { None, Some(u8, [P], [(P, u8)]) }
        fn p(x: i64) -> P { P { n: N { }, x: (x, x < 0), y: 7 } }
        fn main() -> ([P], E, [P]) {
            let mut a = [p(1); 3];
            a[1] = p(-2);
            a[2].y = 9;
            ([p(5); 0], E::Some(4, a, [(p(3), 1); 2]), [p(6); 1])
        }";
    let nothing = "struct N { } fn main() -> N { N { } }";
    for simple in ["fn main() { }", nothing, &deep(100), arrays_of_structs] {
        let (code, out) = build(simple);
        assert_eq!((code, output(&mut Command::new(exe))), (Some(0), troth(&["run", src])), "{out}");
    }

    let (code, out) = build(
        "enum E { None, One(i8), Many([bool], S) }
        struct S { n: u64, on: bool }
        fn twice(n: u64) -> u64 { if n == 0 { 0 } else { twice(n - 1) } }
        fn main(mut a: [bool], n: i8, on: bool, m: u64) -> (E, E, E, u64, [i8]) {
            if a.len() > 0 { a[0] = !a[0]; }
            let last = E::Many(a, S { n: m, on: on });
            (E::None, E::One(n), last, twice(m), [n; 2])
        }",
    );
    assert!(
        code == Some(0) && out.contains("built with rustc ") && out.contains("tested, not proved"),
        "{out}"
    );
    let runs = [
        ["[true, false]", "-128", "true", "7"],
        ["[]", "127", "false", "0"],
        ["[false]", " 0 ", "true", "300"],
        ["[]", "-0x1_0", "true", "1_0"],
    ];
    for args in runs {
        let interpreted = troth(&[&["run", src], &args[..]].concat());
        assert_eq!(output(Command::new(exe).args(args)), interpreted, "{args:?}");
        assert_eq!(interpreted.0, Some(0), "{interpreted:?}");
    }
    let wrong: [(&[&str], &str); 10] = [
        (&[], "takes 4 arguments, not 0"),
        (&["[1]", "0", "true", "0"], "\"[1]\" isn't an array"),
        (&["[true", "0", "true", "0"], "isn't an array"),
        (&["[true,", "0", "true", "0"], "isn't an array"),
        (&["[true,]", "0", "true", "0"], "isn't an array"),
        (&["[]", "128", "true", "0"], "\"128\" isn't a number from -128 to 127"),
        (&["[]", "+5", "true", "0"], "\"+5\" isn't a number"),
        (&["[]", "0x", "true", "0"], "\"0x\" isn't a number"),
        (&["[]", "0", "1", "0"], "isn't `true` or `false`"),
        (&["[]", "0", "true", "-1"], "isn't a number from 0"),
    ];
    for (args, message) in wrong {
        let (code, out) = output(Command::new(exe).args(args));
        assert!(code == Some(2) && out.contains(message), "{args:?}: {out}");
    }
    let (code, out) = output(Command::new(exe).args(["[]", "0", "true", "18446744073709551615"]));
    assert!(code == Some(3) && out.contains("out of memory or stack"), "{out}");

    // Two of these arrays wouldn't fit, and the second one is only there for a proof.
    let (code, out) = build(
        "fn same(a: [u8], b: [u8]) requires { a.len() == b.len() } { }
        fn main() -> u64 { let mut a: [u8] = [1; 600000]; let b = a; a[0] = 2; same(a, b); a.len() }",
    );
    assert_eq!(code, Some(0), "{out}");
    assert_eq!(output(Command::new(exe).env("TROTH_MEMORY_MB", "1")), (Some(0), "600000\n".into()));
}

/// What `troth build` says about copies, and that `--no-copies` refuses them.
#[test]
fn notes() {
    let folder = Exe::new();
    std::fs::create_dir(&folder.0).unwrap();
    let troth =
        |args: &[&str]| output(Command::new(env!("CARGO_BIN_EXE_troth")).args(args).current_dir(&folder.0));
    let path = |name: &str| folder.0.join(name);
    let set = "fn set(mut a: [i64]) -> [i64]
    requires { a.len() > 0 }
    ensures { result.len() == old(a).len() }
{
    a[0] = 5;
    a
}
";
    let main = "fn main() -> ([i64], [i64], [i64]) {
    let a = [1, 2];
    let b = set(a);
    assert a[1] == 2;
    (a, b, a)
}
";
    std::fs::write(path("two.troth"), format!("{set}{main}")).unwrap();
    let (code, out) = troth(&["build", "two.troth", "two"]);
    let notes = "two.troth:10:13: note: this copies an array, because it is read again later
two.troth:12:5: note: this copies an array, because it is needed twice here
";
    assert!(code == Some(0) && out.contains(notes) && out.contains("two: built with"), "{out}");
    assert_eq!(out.matches("note: this copies").count(), 2, "{out}");
    assert_eq!(output(&mut Command::new(path("two"))), (Some(0), "([1, 2], [5, 2], [1, 2])\n".into()));

    // A program from before stays, and there is no new one.
    std::fs::write(path("old"), "before").unwrap();
    for args in [["two.troth", "old", "--no-copies"], ["--no-copies", "two.troth", "new"]] {
        let (code, out) = troth(&["build", args[0], args[1], args[2]]);
        assert!(code == Some(1) && !out.contains("built with") && !out.contains("note:"), "{out}");
        for place in ["10:13", "12:5"] {
            assert!(out.contains(&format!("two.troth:{place}: error[array-copied]: this copies")), "{out}");
        }
    }
    assert_eq!(std::fs::read(path("old")).unwrap(), b"before");
    assert!(!path("new").exists());

    std::fs::write(path("one.troth"), set.to_string() + "fn main() -> [i64] { set([1, 2]) }").unwrap();
    let (code, out) = troth(&["build", "one.troth", "old", "--no-copies"]);
    assert!(code == Some(0) && !out.contains("copies an array"), "{out}");
    assert_eq!(output(&mut Command::new(path("old"))), (Some(0), "[5, 2]\n".into()));
    // A program that runs in a loop.
    let step = "fn start() -> [u8] { [33] }
fn step(s: [u8], input: [u8]) -> ([u8], [u8]) { (input, input) }
";
    std::fs::write(path("loop.troth"), step).unwrap();
    let (code, out) = troth(&["build", "loop.troth", "loop"]);
    assert!(code == Some(0) && out.contains("loop.troth:2:49: note: this copies an array, because"), "{out}");
    let (code, out) = troth(&["build", "loop.troth", "loop2", "--no-copies"]);
    assert!(code == Some(1) && out.contains("error[array-copied]") && !path("loop2").exists(), "{out}");
    // Not a program with this name.
    for args in [["one.troth", "--no-copies"], ["--no-copies", "one.troth"]] {
        let (code, out) = troth(&["build", args[0], args[1]]);
        assert!(code == Some(2) && out.contains("usage:") && !path("--no-copies").exists(), "{out}");
    }
    std::fs::remove_dir_all(&folder.0).unwrap();
}

/// What is written where, apart from the program itself.
#[test]
fn files() {
    let folder = Exe::new();
    std::fs::create_dir(&folder.0).unwrap();
    let write = |name: &str, text: &str| std::fs::write(folder.0.join(name), text).unwrap();
    let troth =
        |args: &[&str]| output(Command::new(env!("CARGO_BIN_EXE_troth")).args(args).current_dir(&folder.0));
    let names = || {
        let names =
            std::fs::read_dir(&folder.0).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap());
        names.collect::<std::collections::BTreeSet<_>>()
    };
    let source = "fn main(n: u64) -> [u8] { if n < 100000000 { [200; n] } else { [200; 0] } }";
    write("a", source);
    // `rustc` would take these for options, for a file with options, and for the terminal.
    write("args", "a");
    for name in ["-x", "@args", "-", "p"] {
        let (code, out) = troth(&["build", "a", name]);
        assert_eq!(code, Some(0), "{name}: {out}");
        assert_eq!(output(Command::new(folder.0.join(name)).arg("2")), (Some(0), "[200, 200]\n".into()));
    }
    assert_eq!(std::fs::read_to_string(folder.0.join("a")).unwrap(), source);
    let before = names();
    assert_eq!(before.iter().map(|n| n.as_str()).collect::<Vec<_>>(), ["-", "-x", "@args", "a", "args", "p"]);

    write("a", "fn main() { assert false; }");
    assert_eq!(troth(&["build", "a", "p"]).0, Some(1));
    write("a", "fn main() { }");
    for name in ["..", "no/p", "b.TROTH"] {
        assert_eq!(troth(&["build", "a", name]).0, Some(2), "{name}");
    }
    assert_eq!(names(), before);
    let program = folder.0.join("p");
    let sysroot = output(Command::new("rustc").args(["--print", "sysroot"])).1;
    let bytes = std::fs::read(&program).unwrap();
    assert!(
        !bytes.windows(sysroot.trim().len()).any(|w| w == sysroot.trim().as_bytes()),
        "it names a folder"
    );

    // The results take 16 bytes for each element.
    let run = |mb: &str| output(Command::new(&program).arg("5000000").env("TROTH_MEMORY_MB", mb)).0;
    assert_eq!(["64", "100", "0", "1x"].map(run), [Some(3), Some(0), Some(2), Some(2)]);
    std::fs::remove_dir_all(&folder.0).unwrap();
}

/// Where the operands are at the ends of their types.
#[test]
fn arithmetic() {
    use runtime::Stop::{DivZero, Overflow};
    use runtime::*;
    let (min, max, all) = (i64::MIN, i64::MAX, u64::MAX as i128);
    assert_eq!([rem(min, -1, min, max), div(min, -1, min, max)], [Err(Overflow); 2]);
    // The quotient is 128, and in the last one 3.
    assert_eq!([rem(-128i64, -1, -128, 127), rem(7i64, 2, 4, 9)], [Err(Overflow); 2]);
    assert_eq!([rem(-7i64, 2, -128, 127), div(-7i64, 2, -128, 127)], [Ok(-1), Ok(-3)]);
    assert_eq!(rem(7i64, 2, 3, 9), Err(Overflow));
    // Zero counts before the range.
    assert_eq!([div(1i64, 0, 5, 5), rem(1i64, 0, 5, 5)], [Err(DivZero); 2]);
    assert_eq!(mul(all, all, 0, all), Err(Overflow));
    assert_eq!([sub(0u64, 1, 0, 9), add(u64::MAX, 1, 0, u64::MAX)], [Err(Overflow); 2]);
    assert_eq!([add(4i64, 5, 0, 9), sub(4i64, 4, 0, 9)], [Ok(9), Ok(0)]);
    assert_eq!([add(5i64, 5, 0, 9), sub(4i64, 5, 0, 9)], [Err(Overflow); 2]);
    assert_eq!([-1i64, 0, 9, 10].map(|n| fit(n, 0, 9)), [Err(Overflow), Ok(0), Ok(9), Err(Overflow)]);
}
