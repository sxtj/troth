//! `start` and `step` in a loop, on real input and output: `troth serve`, which runs them in the Lean semantics, and native
//! programs.

mod engine;

use engine::engine;
use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};
use troth::checker::Checker;

struct Folder(PathBuf);

impl Folder {
    fn new() -> Folder {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("troth-serve-{}-{n}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        Folder(dir)
    }

    fn file(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        std::fs::write(&path, text).unwrap();
        path
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        std::fs::remove_dir_all(&self.0).unwrap();
    }
}

fn spawn(command: &mut Command) -> Child {
    command.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap()
}

/// The exit code, the output and the messages.
fn run(command: &mut Command, input: &[u8]) -> (Option<i32>, Vec<u8>, String) {
    let mut child = spawn(command);
    let mut stdin = child.stdin.take().unwrap();
    let input = input.to_vec();
    // A program that stops early doesn't read all.
    let writer = std::thread::spawn(move || _ = stdin.write_all(&input));
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    (out.status.code(), out.stdout, String::from_utf8(out.stderr).unwrap())
}

fn troth(args: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_troth"));
    command.args(args);
    command
}

/// Bytes of every value, with no pattern that fits the size of a chunk.
fn bytes(n: usize) -> Vec<u8> {
    let mut x = 1u32;
    let mut next = || {
        x = x.wrapping_mul(1_103_515_245).wrapping_add(12_345);
        (x >> 16) as u8
    };
    (0..n).map(|_| next()).collect()
}

/// Returns the chunk before, and the number of calls at the end. The input is only read, and the state is an array.
const LATE: &str = "struct S { last: [u8], calls: u8 }
    fn start() -> S { S { last: [33], calls: 0 } }
    fn step(s: S, input: [u8]) -> (S, [u8]) {
        let calls = if s.calls < 255 { s.calls + 1 } else { 255 };
        if input.len() == 0 { return (s, [calls]); }
        (S { last: input, calls: calls }, s.last)
    }";

/// Writes what it reads, and `!` at the end. The arrays of the state have several owners in a native program, and the input has one.
const SHARED: &str = "struct S { a: [u8], b: [u8] }
    fn start() -> S { let x: [u8] = [33]; S { a: x, b: x } }
    fn step(s: S, input: [u8]) -> (S, [u8]) {
        if input.len() == 0 { return (s, s.a); }
        let mut b = s.b;
        if b.len() > 0 { b[0] = 33; }
        (S { a: b, b: s.a }, input)
    }";

/// Writes what it reads. Only the arrays from `start` have several owners.
const FIRST: &str = "struct S { a: [u8], b: [u8] }
    fn start() -> S { let x: [u8] = [33]; S { a: x, b: x } }
    fn step(s: S, input: [u8]) -> (S, [u8]) {
        let mut a = s.a;
        if a.len() > 0 { a[0] = 33; }
        (S { a: a, b: s.b }, input)
    }";

/// Writes `!` and what it reads, a chunk later. Only the arrays from `step` have several owners.
const NEXT: &str = "struct S { a: [u8], b: [u8] }
    fn start() -> S { S { a: [33], b: [33] } }
    fn step(s: S, input: [u8]) -> (S, [u8]) { (S { a: input, b: input }, s.a) }";

#[test]
fn filters() {
    let dir = Folder::new();
    let examples = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/loops");
    let upper = |input: &[u8]| input.to_ascii_uppercase();
    let count = |input: &[u8]| {
        let lines = input.iter().filter(|b| **b == 10).count();
        format!("{lines:20} {:20}\n", input.len()).into_bytes()
    };
    let late = |chunk: usize| {
        move |input: &[u8]| {
            let kept = input.len().div_ceil(chunk).saturating_sub(1) * chunk;
            let start: &[u8] = if input.is_empty() { &[] } else { &[33] };
            [start, &input[..kept], &[input.len().div_ceil(chunk) as u8 + 1]].concat()
        }
    };
    type Expected<'a> = &'a dyn Fn(&[u8]) -> Vec<u8>;
    let shared = |input: &[u8]| [input, b"!"].concat();
    let next = |input: &[u8]| [b"!", input].concat();
    let programs: [(PathBuf, Expected, Expected); 6] = [
        (format!("{examples}/upper.troth").into(), &upper, &upper),
        (format!("{examples}/count.troth").into(), &count, &count),
        (dir.file("late.troth", LATE), &late(1024), &late(1 << 16)),
        (dir.file("shared.troth", SHARED), &shared, &shared),
        (dir.file("first.troth", FIRST), &<[u8]>::to_vec, &<[u8]>::to_vec),
        (dir.file("next.troth", NEXT), &next, &next),
    ];
    for (file, served, built) in programs {
        let file = file.to_str().unwrap();
        let exe = dir.0.join("program");
        let (code, _, messages) = run(&mut troth(&["build", file, exe.to_str().unwrap()]), b"");
        assert_eq!(code, Some(0), "{messages}");
        for n in [0, 1, 1023, 1024, 1025, 5000] {
            let input = bytes(n);
            // From a file, where each `read` gives as much as it is asked for.
            let from = |command: &mut Command| {
                let path = dir.0.join("input");
                std::fs::write(&path, &input).unwrap();
                let out = command.stdin(std::fs::File::open(path).unwrap()).output().unwrap();
                (out.status.code(), out.stdout, String::from_utf8(out.stderr).unwrap())
            };
            assert_eq!(
                from(&mut troth(&["serve", file])),
                (Some(0), served(&input), "".into()),
                "{file} {n}"
            );
            assert_eq!(from(&mut Command::new(&exe)), (Some(0), built(&input), "".into()), "{file} {n}");
        }
        let input = bytes(200_000);
        if file.ends_with("late.troth") {
            continue;
        }
        assert_eq!(run(&mut Command::new(&exe), &input), (Some(0), built(&input), "".into()), "{file}");
    }
}

/// An answer comes before the next question is asked.
#[test]
fn dialogue() {
    let dir = Folder::new();
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/loops/upper.troth");
    let exe = dir.0.join("program");
    assert_eq!(run(&mut troth(&["build", file, exe.to_str().unwrap()]), b"").0, Some(0));
    for mut command in [troth(&["serve", file]), Command::new(&exe)] {
        // The limit on time is for the proof. The loop runs longer than that here.
        let limit = Duration::from_secs(5);
        let mut child = spawn(command.env("TROTH_SECONDS", limit.as_secs().to_string()));
        let (mut stdin, mut stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
        let (send, answers) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            for _ in 0..2 {
                let mut answer = [0; 4];
                stdout.read_exact(&mut answer).unwrap();
                send.send(answer).unwrap();
            }
            // Now nobody reads any more. Says so by dropping `send`, and only then.
            drop(stdout);
            drop(send);
        });
        let long = Duration::from_secs(20);
        for question in ["one\n", "two "] {
            if question == "two " && command.get_program() != exe.as_os_str() {
                std::thread::sleep(limit + Duration::from_secs(1));
            }
            stdin.write_all(question.as_bytes()).unwrap();
            assert_eq!(answers.recv_timeout(long).unwrap(), question.to_uppercase().as_bytes());
        }
        assert!(answers.recv_timeout(long).is_err());
        stdin.write_all(b"three\n").unwrap();
        let start = Instant::now();
        let code = loop {
            match child.try_wait().unwrap() {
                Some(status) => break status.code(),
                None => assert!(start.elapsed() < long, "it waits for more input"),
            }
            std::thread::sleep(Duration::from_millis(10));
        };
        assert_eq!(code, Some(2));
    }
}

/// What can't be read isn't the end of the input, and what can't be written isn't written.
#[test]
fn input_and_output_that_fail() {
    let dir = Folder::new();
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/loops/upper.troth");
    let (exe, main) = (dir.0.join("upper"), dir.0.join("main"));
    let main_file = dir.file("main.troth", "fn main() -> u64 { 1 }");
    for (file, exe) in [(file, &exe), (main_file.to_str().unwrap(), &main)] {
        assert_eq!(run(&mut troth(&["build", file, exe.to_str().unwrap()]), b"").0, Some(0));
    }
    let input = dir.file("input", "hello");
    let open = || std::fs::File::open(&input).unwrap();
    let write_only = || std::fs::File::create(dir.0.join("other")).unwrap();
    let code = |command: &mut Command| {
        let out = command.stderr(Stdio::piped()).spawn().unwrap().wait_with_output().unwrap();
        assert!(!out.stderr.is_empty());
        out.status.code()
    };
    for command in [&|| troth(&["serve", file]), &|| Command::new(&exe)] as [&dyn Fn() -> Command; 2] {
        // A folder.
        assert_eq!(
            code(command().stdin(std::fs::File::open(&dir.0).unwrap()).stdout(Stdio::null())),
            Some(2)
        );
        assert_eq!(code(command().stdin(write_only()).stdout(Stdio::null())), Some(2));
        assert_eq!(code(command().stdin(open()).stdout(open())), Some(2));
    }
    assert_eq!(code(Command::new(&main).stdout(open())), Some(2));
}

/// The state counts the calls, and only three are allowed.
const THREE: &str = "fn start() -> u64 ensures { result == 0 } { 0 }
    fn step(s: u64, input: [u8]) -> (u64, [u8]) requires { s < 3 } ensures { result.0 == s + 1 } { (s + 1, input) }";

#[test]
fn requires_is_checked_before_each_call() {
    let dir = Folder::new();
    let file = dir.file("three.troth", THREE);
    let file = file.to_str().unwrap();
    let input = bytes(5000);
    let (code, out, messages) = run(&mut troth(&["serve", file]), &input);
    assert_eq!((code, out), (Some(1), input[..3 * 1024].to_vec()), "{messages}");
    assert!(messages.contains("`requires` of `step` is false for call 4"), "{messages}");
    // A native program can't check it, so it has to be proved.
    let exe = dir.0.join("program");
    let build = |src: &str| {
        let file = dir.file("other.troth", src);
        run(&mut troth(&["build", file.to_str().unwrap(), exe.to_str().unwrap()]), b"")
    };
    let first = "fn start() -> u64 { 9 } fn step(s: u64, input: [u8]) -> (u64, [u8]) requires { s < 3 } ensures { result.0 == 0 }
        { (0, input) }";
    let input = "fn start() -> u64 { 0 } fn step(s: u64, input: [u8]) -> (u64, [u8]) requires { input.len() < 9 } { (0, input) }";
    // Right only if both chunks are the same.
    let same = "fn start() -> u64 ensures { result == 0 } { 0 }
        fn step(s: u64, input: [u8]) -> (u64, [u8]) requires { s <= input.len() } ensures { result.0 == input.len() }
        { (input.len(), input) }";
    let never = "fn start() -> u64 requires { 1 > 2 } { 0 } fn step(s: u64, input: [u8]) -> (u64, [u8]) { (s, input) }";
    for src in [THREE, first, input, same, never] {
        let (code, _, messages) = build(src);
        assert!(code == Some(1) && messages.contains("error[step-requires]"), "{messages}");
        assert!(!exe.exists());
    }
    let holds = first.replace("-> u64 { 9 }", "-> u64 ensures { result == 2 } { 2 }");
    let (code, _, messages) = build(&holds);
    assert_eq!(code, Some(0), "{messages}");
}

#[test]
fn refused_before_anything_is_read() {
    let step = "fn step(s: u64, input: [u8]) -> (u64, [u8])";
    let cases = [
        ("fn main() { }".into(), 2, "no functions `start` and `step`"),
        (
            format!("fn start() -> u64 {{ 0 }} {step} ensures {{ result.0 == 1 }} {{ (s, input) }}"),
            1,
            "error",
        ),
        (format!("fn start(n: u64) -> u64 {{ n }} {step} {{ (s, input) }}"), 1, ":1:4: error[step-shape]"),
        (format!("fn start() -> i64 {{ 0 }} {step} {{ (s, input) }}"), 1, "error[step-shape]"),
        (
            "fn start() -> u64 { 0 } fn step(s: u64, input: [i8]) -> (u64, [i8]) { (s, input) }".into(),
            1,
            "error[step-shape]",
        ),
        (
            "fn start() -> u64 { 0 } fn step(s: u64, input: [u8]) -> [u8] { input }".into(),
            1,
            "error[step-shape]",
        ),
        (
            "fn start() -> u64 { 0 } fn step(s: &mut u64, input: [u8]) -> (u64, [u8]) { (0, input) }".into(),
            1,
            "error[step-shape]",
        ),
        (
            format!("fn start() -> u64 {{ 0 }} {step} {{ while true {{ }} (s, input) }}"),
            1,
            ":1:28: error[step-partial]",
        ),
        (
            format!("fn start() -> u64 {{ while true {{ }} 0 }} {step} {{ (s, input) }}"),
            1,
            ":1:4: error[step-partial]",
        ),
    ];
    let dir = Folder::new();
    for (src, code, message) in cases {
        let file = dir.file("a.troth", &src);
        let file = file.to_str().unwrap();
        for command in [&["serve", file][..], &["serve", file, "--partial"]] {
            if command.len() == 3 && message.contains("partial") {
                continue;
            }
            let (exit, out, messages) = run(&mut troth(command), b"x");
            assert_eq!((exit, out.as_slice()), (Some(code), &b""[..]), "{src}\n{messages}");
            assert!(messages.contains(message), "{src}\n{messages}");
        }
    }
    let partial = format!(
        "fn start() -> u64 {{ 0 }} {step} {{ let mut i = 9; while i > 0 {{ i = i - 1; }} (s, input) }}"
    );
    let file = dir.file("a.troth", &partial);
    let out = run(&mut troth(&["serve", file.to_str().unwrap(), "--partial"]), b"x");
    assert_eq!(out, (Some(0), b"x".to_vec(), "".into()));
}

/// `trothck serve` believes nobody.
#[test]
fn the_checker_checks_again() {
    let checker = Checker::find().unwrap();
    let dir = Folder::new();
    let run = |src: &str, certs: Option<&str>, input: &str| {
        let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
        let report = troth::verify::prove(&c.tree, &checker, &Default::default()).unwrap();
        let tree = dir.file("tree", &troth_core::source::program(&c.tree));
        let proved = troth::checker::certs_text(&report.certs);
        let certs = dir.file("certs", certs.unwrap_or(&proved));
        run(Command::new(&checker.path).arg("serve").args([tree, certs]), input.as_bytes())
    };
    let good = "fn start() -> u64 { 0 } fn step(s: u64, input: [u8]) -> (u64, [u8]) ensures { result.0 == s } { (s, input) }";
    assert_eq!(run(good, None, "2\nhi1\n!0\n"), (Some(0), b"hi!".to_vec(), "".into()));
    // Nothing after the end counts.
    assert_eq!(run(good, None, "0\n2\nhi").1, b"");
    for (input, before) in [("", ""), ("2\nhi", "hi"), ("2\nh", ""), ("x\n", ""), ("-1\nx", "")] {
        let (code, out, messages) = run(good, None, input);
        assert_eq!((code, out.as_slice()), (Some(2), before.as_bytes()), "{messages}");
        assert!(messages.contains("the input was cut off"), "{messages}");
    }
    let isnt_proved = |src: &str, certs: Option<&str>| {
        let (code, out, messages) = run(src, certs, "2\nhi0\n");
        assert_eq!((code, out.as_slice()), (Some(2), &b""[..]), "{src}");
        assert!(messages.contains("the program isn't proved"), "{messages}");
    };
    isnt_proved(good, Some("(certs)"));
    isnt_proved(&good.replace("result.0 == s", "result.0 == 7"), None);
    let shape = "fn start() -> u64 { 0 } fn step(s: u64, input: [i8]) -> (u64, [i8]) { (s, input) }";
    let (code, out, messages) = run(shape, None, "2\nhi0\n");
    assert!(code == Some(2) && out.is_empty() && messages.contains("`step` has to be"), "{messages}");
    // `requires` of `start`.
    let never = "fn start() -> u64 requires { 1 > 2 } { 0 } fn step(s: u64, input: [u8]) -> (u64, [u8]) { (s, input) }";
    let (code, out, messages) = run(never, None, "2\nhi0\n");
    assert!(code == Some(1) && out.is_empty() && messages.contains("`requires` of `start`"), "{messages}");
}

/// Lines for the matching engine: orders with few or many prices, cancelled orders, and lines that make no sense.
fn orders(seed: u32, lines: usize) -> Vec<u8> {
    let mut x = seed.wrapping_mul(2_654_435_761).wrapping_add(1);
    let mut below = |n: u64| {
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        u64::from(x) % n
    };
    const MAX: u64 = 1_000_000_000_000_000;
    let (prices, sizes) = ([2, 20, 400][below(3) as usize], [3, 30, 1000][below(3) as usize]);
    // With buyers below sellers, both sides of the book get full.
    let gap = [0, 0, prices][below(3) as usize];
    let mut out = String::new();
    let mut given = 0u64;
    for _ in 0..lines {
        let price = 1000 + below(prices);
        let line = match below(20) {
            0 => {
                let odd = [
                    "",
                    "\r",
                    "\r\r",
                    "B",
                    "b 1 1",
                    "B 1",
                    "B 1 ",
                    "B 1 1 ",
                    "B  1 1",
                    " B 1 1",
                    "S1 1",
                    "S 1 1 1",
                    "S 1\r1 1",
                    "B 0 1",
                    "S 1 0",
                    "B 1 +1",
                    "S 1 -1",
                    "B 1 1/",
                    "S 1 1:",
                    "C",
                    "C ",
                    "C 0",
                    "C 1 1",
                    "C 1 ",
                    "X 1 1",
                    "B\t1 1",
                    "\u{1} 1 1",
                    "é 1 1",
                    "B 1000000000000001 1",
                    "S 1 1000000000000001",
                    "B 99999999999999999999999999 1",
                    "S 1 18446744073709551617",
                    "\r1",
                    "BB 1 1",
                    "CC 1",
                    "C 1000000000000001",
                ];
                odd[below(odd.len() as u64) as usize].into()
            }
            1 => format!("B {} {}", MAX, 1 + below(sizes)),
            2 => format!("S 0001 {}", 1 + below(3) * (MAX / 2 - 1)),
            // Mostly of the newest, which are still there.
            3..7 => {
                let back = if below(4) == 0 { given + 2 } else { 40 };
                format!("C {}", (given + 2).saturating_sub(below(back)))
            }
            n => {
                given += 1;
                let side = if n % 2 == 0 { "B" } else { "S" };
                format!("{side} {} {}", if n % 2 == 0 { price } else { price + gap }, 1 + below(sizes))
            }
        };
        out += &line;
        out += if below(9) == 0 { "\r\n" } else { "\n" };
    }
    out += ["", "B 1 1", "C 1\r"][below(3) as usize];
    out.into_bytes()
}

/// The matching engine writes what a second one writes, however its input is cut.
#[test]
fn matching() {
    let dir = Folder::new();
    let file = concat!(env!("CARGO_MANIFEST_DIR"), "/../../examples/loops/matching.troth");
    let exe = dir.0.join("program");
    let (code, _, messages) = run(&mut troth(&["build", file, exe.to_str().unwrap()]), b"");
    assert_eq!(code, Some(0), "{messages}");
    let mut kinds = [0; 128];
    for seed in 0..200 {
        let input = orders(seed, 1000);
        let expected = engine(&input);
        expected.split(|b| *b == b'\n').filter_map(|line| line.first()).for_each(|b| kinds[*b as usize] += 1);
        let (code, out, messages) = run(&mut Command::new(&exe), &input);
        assert!(code == Some(0) && out == expected, "seed {seed}: {messages}");
    }
    for kind in b"ATRFCE" {
        assert!(kinds[*kind as usize] > 2000, "{kinds:?}");
    }
    // Every part of the input ends anywhere in a line, and the next one waits for the answers to this one. So it is read alone.
    let (mut child, input) = (spawn(&mut Command::new(&exe)), orders(1, 600));
    let (mut stdin, mut stdout) = (child.stdin.take().unwrap(), child.stdout.take().unwrap());
    let (mut at, mut seen) = (0, 0);
    let mut sizes = bytes(20_000).into_iter().map(|b| 1 + b as usize % 30);
    while at < input.len() {
        let mut end = at;
        let answers = loop {
            end = input.len().min(end + sizes.next().unwrap_or(30));
            let answers = engine(&input[..end]);
            if answers.len() > seen || end == input.len() {
                break answers;
            }
        };
        stdin.write_all(&input[at..end]).unwrap();
        let mut answer = vec![0; answers.len() - seen];
        stdout.read_exact(&mut answer).unwrap();
        assert_eq!(
            String::from_utf8_lossy(&answer),
            String::from_utf8_lossy(&answers[seen..]),
            "after {end} bytes"
        );
        (at, seen) = (end, answers.len());
    }
    drop(stdin);
    let mut rest = vec![];
    stdout.read_to_end(&mut rest).unwrap();
    assert!(rest.is_empty() && child.wait().unwrap().success());
    // The meaning in Lean, which checks `requires` before each call.
    let input = orders(2, 500);
    let (code, out, messages) = run(&mut troth(&["serve", file]), &input);
    assert_eq!(
        (code, String::from_utf8_lossy(&out)),
        (Some(0), String::from_utf8_lossy(&engine(&input))),
        "{messages}"
    );
}
