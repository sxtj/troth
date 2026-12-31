//! One program in several files: that it is the same program as in one file, and that every message names the right file.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use troth::diag::{Diag, Sources, Span, render};
use troth::{compile, compile_files, parser, sha256};

fn programs(dir: &str) -> Vec<String> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(dir);
    let mut paths: Vec<PathBuf> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    paths.retain(|p| p.extension().is_some_and(|e| e == "troth"));
    paths.sort();
    paths.into_iter().map(|p| std::fs::read_to_string(p).unwrap()).collect()
}

fn sources(files: &[(&str, &str)]) -> Sources {
    Sources::new(files.iter().map(|(name, text)| (name.to_string(), text.to_string())).collect())
}

/// Every program, cut into a file for each item, gives the same tree, and every position is the same place.
#[test]
fn a_file_for_each_item() {
    let mut all: Vec<String> =
        ["examples", "examples/loops", "frontend", "tests/run"].into_iter().flat_map(programs).collect();
    all.extend((0..200).map(|seed| troth::r#gen::generate(seed).0));
    let (mut files, mut places) = (0, 0);
    for src in all {
        let whole = compile(&src).unwrap();
        // The first file has no item, and each comment is in the file of the item before it.
        let mut cuts: Vec<usize> = parser::parse(&src).unwrap().items.iter().map(|s| s.start).collect();
        cuts.insert(0, 0);
        cuts.push(src.len());
        let texts: Vec<&str> = cuts.windows(2).map(|c| &src[c[0]..c[1]]).collect();
        let parts = Sources::new(
            texts.iter().enumerate().map(|(k, text)| (k.to_string(), text.to_string())).collect(),
        );
        let c = compile_files(&parts).unwrap();
        assert!((&c.tree, &c.names, &c.indexed) == (&whole.tree, &whole.names, &whole.indexed), "{src}");
        assert_eq!(c.spans.len(), whole.spans.len());
        for (part, whole) in c.spans.iter().zip(&whole.spans) {
            let (name, text, span) = parts.at(*part);
            let k: usize = name.parse().unwrap();
            assert_eq!(text, texts[k]);
            assert_eq!(Span { start: cuts[k] + span.start, end: cuts[k] + span.end }, *whole, "{src}");
        }
        files += texts.len();
        places += c.spans.len();
    }
    assert!(files > 2000 && places > 30_000, "{files} files, {places} places");
}

/// The first error of a program: its code, its file and where it is there.
fn error(files: &[(&str, &str)]) -> (&'static str, String, usize, usize) {
    let all = sources(files);
    let d = compile_files(&all).err().unwrap_or_else(|| panic!("{files:?} was accepted")).remove(0);
    let (name, _, span) = all.at(d.span);
    (d.code, name.into(), span.start, span.end)
}

/// What is wrong with a file, and where, doesn't depend on the files before and after it, at least if they define no types. Which type of a
/// cycle gets the blame does.
#[test]
fn other_files_change_no_error() {
    let programs = programs("tests/negative");
    assert!(programs.len() > 300);
    let (comment, item) = ("// no line break at the end", "const ONLY_HERE: u8 = 1;");
    for src in programs {
        let alone = compile(&src).err().unwrap();
        for files in [
            [("empty", ""), ("this", &src), ("after", item)],
            [("before", item), ("this", &src), ("empty", "")],
            [("before", item), ("comment", comment), ("this", &src)],
        ] {
            let all = sources(&files);
            let diags = compile_files(&all).err().unwrap();
            let found: Vec<Diag> = diags
                .iter()
                .map(|d| {
                    let (name, text, span) = all.at(d.span);
                    assert_eq!((name, text), ("this", &src[..]), "{d:?}");
                    assert_eq!(all.render(d), render("this", &src, &Diag { span, ..d.clone() }));
                    // Only that has a new end.
                    let message = d.message.split(", at this:").next().unwrap().to_string();
                    Diag { span, message, ..d.clone() }
                })
                .collect();
            assert_eq!(found, alone, "{src}");
            assert_eq!(all.json("rejected", &diags).matches("\"file\":\"this\"").count(), alone.len());
        }
    }
}

/// Nothing that starts in one file ends in the next, also where the two texts together would be a program.
#[test]
fn a_file_ends_with_its_last_token() {
    for (a, b, code, start, end) in [
        ("fn f() {", "}", "syntax", 8, 8),
        ("fn f() ", "{ }", "syntax", 7, 7),
        ("const A: u8 = 1", ";", "syntax", 15, 15),
        ("const A: u8 =\n// 1;", "1;", "const-value", 19, 19),
        ("const A: u8 = b'", "\n';", "bad-byte", 14, 16),
        // Alone, a carriage return is an error. With the line feed of the next file, it would end a line.
        ("fn f() { }\r", "\nfn g() { }", "control-character", 10, 11),
        ("spec", "fn f() -> bool { true }", "syntax", 4, 4),
    ] {
        assert_eq!(error(&[("a", a), ("b", b)]), (code, "a".into(), start, end), "{a:?} {b:?}");
        assert_eq!(error(&[("a", a)]), (code, "a".into(), start, end), "{a:?}");
        assert_eq!(error(&[("", ""), ("a", a), ("b", b)]).1, "a");
    }
    // In the second file, both at its start and at its end.
    assert_eq!(error(&[("a", "fn f() { }"), ("b", "}")]), ("syntax", "b".into(), 0, 1));
    assert_eq!(error(&[("a", "fn f() { }"), ("b", ""), ("c", "fn")]), ("syntax", "c".into(), 2, 2));
    // A comment without an end of the line hides nothing in the next file.
    let c =
        compile_files(&sources(&[("a", "fn f() { } // f"), ("b", "fn g() { }"), ("c", "//")])).ok().unwrap();
    assert_eq!(c.tree.len(), 2);
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("troth-files-{}-{name}", std::process::id()));
    _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Exit code, standard output and standard error. The arguments are words.
fn troth(dir: &Path, args: &str) -> (i32, String, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_troth"));
    let out = command.args(args.split(' ')).current_dir(dir).stdin(Stdio::null()).output().unwrap();
    let [stdout, stderr] = [out.stdout, out.stderr].map(|bytes| String::from_utf8(bytes).unwrap());
    (out.status.code().unwrap(), stdout, stderr)
}

fn write(dir: &Path, files: &[(&str, &str)]) {
    files.iter().for_each(|(name, text)| std::fs::write(dir.join(name), text).unwrap());
}

const LIMIT: &str = "/// Used by b.troth.
const MOST: u64 = 100;
struct Count { n: u64 }
spec fn small(c: Count) -> bool { c.n <= MOST }
fn least(a: u64, b: u64) -> u64
    ensures { result <= a, result <= b, result == a || result == b }
{ if a <= b { a } else { b } }";

const ADD: &str = "fn add(c: Count, n: u64) -> Count
    requires { small(c), n <= MOST }
    ensures { small(result), result.n >= c.n }
{ Count { n: least(c.n + n, MOST) } }";

/// Each name can be used in every file, in both orders, and the answer lists all files.
#[test]
fn prove_two_files() {
    let dir = scratch("prove");
    let wrong = ADD.replace("result.n >= c.n", "result.n > c.n");
    write(&dir, &[("a.troth", LIMIT), ("b.troth", ADD), ("wrong.troth", &wrong)]);
    let (code, out, err) = troth(&dir, "prove a.troth b.troth");
    let end = "file a.troth\nfile b.troth\n2 files: verified, trothck accepted 6 of 6 obligations\n";
    assert!(code == 0 && out.ends_with(end), "{out}{err}");
    let (code, out, _) = troth(&dir, "prove b.troth a.troth");
    let end = "file b.troth\nfile a.troth\n2 files: verified, trothck accepted 6 of 6 obligations\n";
    assert!(code == 0 && out.ends_with(end), "{out}");
    let (code, out, _) = troth(&dir, "prove a.troth b.troth --json");
    let start = "{\"schema\":1,\"status\":\"verified\",\"files\":[\"a.troth\",\"b.troth\"],\"functions\":[";
    assert!(code == 0 && out.starts_with(start), "{out}");
    let (code, out, _) = troth(&dir, "check a.troth b.troth");
    assert_eq!((code, &out[..]), (0, "a.troth + b.troth: ok\n"));
    let ok = "{\"status\":\"ok\",\"files\":[\"a.troth\",\"b.troth\"],\"diagnostics\":[]}\n";
    for args in ["check a.troth b.troth --json", "check --json a.troth b.troth"] {
        assert_eq!(troth(&dir, args), (0, ok.into(), String::new()));
    }

    // One that is missing is noticed, or its functions aren't in the answer.
    let (code, _, err) = troth(&dir, "prove b.troth");
    assert!(code == 1 && err.starts_with("b.troth:1:11: error[undefined-type]"), "{err}");
    let (code, out, _) = troth(&dir, "prove a.troth");
    assert!(
        code == 0
            && !out.contains("add")
            && out.ends_with("a.troth: verified, trothck accepted 3 of 3 obligations\n"),
        "{out}"
    );

    let (code, out, _) = troth(&dir, "prove a.troth wrong.troth");
    let error = "wrong.troth:4:3: error[postcondition]";
    let end = "\nfile a.troth\nfile wrong.troth\n2 files: NOT verified, trothck accepted ";
    assert!(code == 1 && out.starts_with(error) && out.contains(end), "{out}");
    let (code, out, _) = troth(&dir, "prove a.troth wrong.troth --json");
    let places = |file| out.matches(&format!(",\"file\":\"{file}\",\"line\":")).count();
    assert_eq!((code, places("a.troth"), places("wrong.troth")), (1, 3, 3), "{out}");
    assert!(
        out.contains("\"kind\":\"postcondition\",\"file\":\"wrong.troth\",\"line\":4,\"col\":3,\"end_line\":4,\"end_col\":36"),
        "{out}"
    );
    std::fs::remove_dir_all(dir).unwrap();
}

/// Defined twice is an error, wherever the two are. So no file can change what another one means.
#[test]
fn names_that_are_taken() {
    let dir = scratch("taken");
    write(
        &dir,
        &[
            ("a.troth", LIMIT),
            ("weaker.troth", "\n  spec fn small(c: Count) -> bool { true } fn f(x: u8, x: u8) { }"),
            ("other.troth", "fn MOST() { }"),
        ],
    );
    let taken = "error[duplicate-name]: `small` is already defined";
    let (code, _, err) = troth(&dir, "prove a.troth weaker.troth");
    assert!(code == 1 && err.starts_with(&format!("weaker.troth:2:11: {taken}, at a.troth:4:9\n")), "{err}");
    let (code, _, err) = troth(&dir, "prove weaker.troth a.troth");
    assert!(code == 1 && err.starts_with(&format!("a.troth:4:9: {taken}, at weaker.troth:2:11\n")), "{err}");
    let (code, out, _) = troth(&dir, "check a.troth other.troth --json");
    let want = "\"files\":[\"a.troth\",\"other.troth\"],\"diagnostics\":[{\"code\":\"duplicate-name\",\
        \"message\":\"`MOST` is already defined, at other.troth:1:4\",\"file\":\"a.troth\",\"line\":2,";
    assert!(code == 1 && out.contains(want), "{out}");
    // The same file twice, also under another name.
    for args in ["check a.troth a.troth", "check a.troth ./a.troth"] {
        let (code, _, err) = troth(&dir, args);
        assert!(code == 1 && err.matches("error[duplicate-name]").count() == 4, "{err}");
    }
    // In one file, the message is the old one, and it is for names that aren't those of items.
    write(
        &dir,
        &[("one.troth", "fn f() { } fn f() { }"), ("two.troth", "fn g(x: u8, x: u8) { } fn y() { }")],
    );
    let (_, _, err) = troth(&dir, "check one.troth");
    assert!(err.starts_with("one.troth:1:15: error[duplicate-name]: `f` is already defined\n"), "{err}");
    write(&dir, &[("x.troth", "fn x() { }")]);
    let (_, _, err) = troth(&dir, "check two.troth x.troth");
    assert!(err.starts_with("two.troth:1:13: error[duplicate-name]: `x` is defined twice\n"), "{err}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// The manifest names every file with its hash, and evidence of either kind makes way for the next.
#[test]
fn evidence_names_every_file() {
    let dir = scratch("evidence");
    write(&dir, &[("a.troth", LIMIT), ("b.troth", ADD), ("empty.troth", "")]);
    let manifest = || std::fs::read_to_string(dir.join("ev/manifest.json")).unwrap();
    let hash = |text: &str| sha256::hex(text.as_bytes());
    for _ in 0..2 {
        assert_eq!(troth(&dir, "prove a.troth b.troth empty.troth --evidence ev").0, 0);
        let sources = format!(
            "\n\"sources\":[{{\"file\":\"a.troth\",\"sha256\":\"{}\"}},\n{{\"file\":\"b.troth\",\"sha256\":\"{}\"}},\n{{\"file\":\"empty.troth\",\"sha256\":\"{}\"}}],\n",
            hash(LIMIT),
            hash(ADD),
            hash("")
        );
        assert!(manifest().contains(&sources), "{}", manifest());
        let tree = std::fs::read_to_string(dir.join("ev/program.tree")).unwrap();
        assert_eq!(troth(&dir, "tree a.troth b.troth"), (0, tree, String::new()));
        assert_eq!(troth(&dir, "prove a.troth --evidence ev").0, 0);
        let source = format!("\n\"source\":{{\"file\":\"a.troth\",\"sha256\":\"{}\"}},\n", hash(LIMIT));
        assert!(manifest().contains(&source), "{}", manifest());
    }
    // Every file is read before the old evidence is deleted.
    let (code, _, err) = troth(&dir, "prove a.troth gone.troth --evidence ev");
    assert!(code == 2 && err.starts_with("can't read gone.troth"), "{err}");
    manifest();
    assert_eq!(troth(&dir, "prove b.troth --evidence ev").0, 1);
    assert!(!dir.join("ev/manifest.json").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

/// A pipe has its text only once. If a file were read twice, the proof would be about a program without it.
#[test]
fn a_file_is_read_once() {
    let dir = scratch("once");
    let wrong = "fn wrong(x: u64) -> u64 ensures { result > x } { x }";
    write(&dir, &[("a.troth", "fn f() { }")]);
    for (args, code) in [
        ("prove /dev/stdin a.troth", 1),
        ("prove /dev/stdin a.troth --evidence ev", 1),
        ("prove /dev/stdin --evidence ev", 1),
        ("prove a.troth --approved /dev/stdin --evidence ev", 1),
        ("check /dev/stdin a.troth", 0),
    ] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_troth"));
        command.args(args.split(' ')).current_dir(&dir).stdin(Stdio::piped()).stdout(Stdio::piped());
        let mut child = command.stderr(Stdio::null()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(wrong.as_bytes()).unwrap();
        let out = child.wait_with_output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{args}: {}", String::from_utf8_lossy(&out.stdout));
    }
    assert!(!dir.join("ev/manifest.json").exists());
    std::fs::remove_dir_all(dir).unwrap();
}

/// The approved file is no part of the program, and errors in it are told apart from those in the program.
#[test]
fn approved_contracts_of_two_files() {
    let dir = scratch("approved");
    write(&dir, &[("a.troth", LIMIT), ("b.troth", ADD)]);
    let (code, file, _) = troth(&dir, "contracts a.troth b.troth add least");
    let items: Vec<&str> = file.lines().filter_map(|l| l.split(['(', '{', ':']).next()).collect();
    assert!(
        code == 0 && items[..4] == ["const MOST", "struct Count ", "spec fn small", "fn least"],
        "{file}"
    );
    assert!(file.contains("fn add(") && !file.contains("Used by"), "{file}");
    write(&dir, &[("old", &file), ("more", &file.replace("result.n >= c.n", "result.n > c.n"))]);
    let (code, out, _) = troth(&dir, "prove a.troth b.troth --approved old");
    assert!(code == 0 && out.contains("\nfile a.troth\nfile b.troth\n2 files: verified"), "{out}");
    let (code, out, _) = troth(&dir, "prove a.troth b.troth --approved more");
    assert!(code == 1 && out.starts_with("more:") && out.contains("error[approved-ensures]"), "{out}");
    let (_, out, _) = troth(&dir, "prove a.troth b.troth --approved more --json");
    assert!(out.contains("\"kind\":\"approved-ensures\",\"file\":\"more\",\"line\":"), "{out}");
    // Neither can use a name of the other.
    write(
        &dir,
        &[("names", "fn add(c: Count, n: u64) -> Count;"), ("c.troth", "fn c() { d(); }"), ("d", "fn d();")],
    );
    let (code, _, err) = troth(&dir, "prove a.troth b.troth --approved names");
    assert!(code == 1 && err.starts_with("names:1:11: error[undefined-type]"), "{err}");
    let (code, _, err) = troth(&dir, "prove a.troth c.troth --approved d");
    assert!(code == 1 && err.starts_with("c.troth:1:10: error[undefined-function]"), "{err}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// Every command reads all files, and names the right one.
#[test]
fn all_commands() {
    let dir = scratch("commands");
    let last = "// Two lines,
// so that the first file has other positions.
fn last(a: [u64]) -> u64 { a[a.len() - 1] }
fn max(a: u64, b: u64) -> u64
    ensures { result >= a, result >= b }
{ if a <= b { b } else { a } }";
    write(&dir, &[("a.troth", LIMIT), ("b.troth", last)]);
    let run = |args: &str, code: i32| {
        let (found, out, err) = troth(&dir, args);
        assert_eq!(found, code, "{args}: {out}{err}");
        out + &err
    };
    assert_eq!(run("run a.troth b.troth last [1,2]", 0), "2\n");
    assert_eq!(run("run a.troth b.troth least 1 2", 0), "1\n");
    assert_eq!(run("run a.troth b.troth last []", 1), "b.troth:3:30: fault: overflow\n");
    assert_eq!(run("run a.troth b.troth nothing", 2), "a.troth + b.troth has no function `nothing`\n");
    assert!(run("contracts a.troth b.troth nothing", 2).starts_with("a.troth + b.troth has no function"));
    let out = run("mutate a.troth b.troth", 0);
    assert!(
        out.contains("survives: a.troth:7:6: ") && out.contains("survives: b.troth:6:6: `<=` becomes `<`"),
        "{out}"
    );
    let core = run("core a.troth b.troth", 0);
    assert!(["least", "last", "max"].iter().all(|f| core.contains(f)), "{core}");

    let start = "struct S { n: u8 }\nfn start() -> S ensures { result.n < 9 } { S { n: 0 } }";
    let step = "\nfn step(s: S, input: [u8]) -> (S, [u8])
    requires { s.n < 5, s.n < 9 }
    ensures { result.0.n < 9 }
{ (s, input) }";
    write(&dir, &[("start.troth", start), ("step.troth", step)]);
    let error = "step.troth:3:16: error[step-requires]";
    let out = run("build start.troth step.troth out", 1);
    assert!(out.contains("2 files: verified") && out.contains(error), "{out}");
    write(&dir, &[("step.troth", &step.replace("s.n < 5, ", ""))]);
    assert_eq!(run("serve start.troth step.troth", 0), "");
    write(&dir, &[("step.troth", "\nfn step(s: S, input: [u8]) -> (S, [u8]) { while true { } (s, input) }")]);
    let error = "step.troth:2:4: error[step-partial]";
    assert!(run("serve start.troth step.troth", 1).starts_with(error));
    write(&dir, &[("step.troth", "\nfn step(s: S) { }")]);
    assert!(
        run("serve --partial start.troth step.troth", 1).starts_with("step.troth:2:4: error[step-shape]")
    );

    write(&dir, &[("main.troth", "\n\nfn main(n: u64) requires { n > 1 } { least(n, 1); }")]);
    let error = "main.troth:3:28: error[native-requires]";
    assert!(run("build a.troth main.troth out", 1).starts_with(error));
    let copies = "\nfn both(a: [u8]) -> ([u8], [u8]) { (a, a) }\nfn main() -> ([u8], [u8]) { both([1]) }";
    write(&dir, &[("main.troth", copies)]);
    let out = run("build a.troth main.troth out --no-copies", 1);
    assert!(out.contains("main.troth:2:") && out.contains("error[array-copied]"), "{out}");
    assert_eq!(run("build --no-copies a.troth main.troth out", 1), out);
    let out = run("build a.troth main.troth out", 0);
    assert!(out.lines().any(|l| l.starts_with("main.troth:2:") && l.contains(": note: ")), "{out}");
    // No source is overwritten, whatever its name.
    std::os::unix::fs::symlink("main.troth", dir.join("link")).unwrap();
    assert_eq!(run("build a.troth main.troth link", 2), "link is a source file, and would be lost\n");
    assert_eq!(run("build a.troth main.troth", 2), "main.troth is a source file, and would be lost\n");
    std::fs::copy(dir.join("a.troth"), dir.join("plain")).unwrap();
    assert_eq!(run("build plain main.troth plain", 2), "plain is a source file, and would be lost\n");
    assert_eq!(std::fs::read_to_string(dir.join("main.troth")).unwrap(), copies);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Files are the first argument, and all after it up to the first one that doesn't end in `.troth`. Any other such name is a mistake, or the value of an option.
#[test]
fn which_arguments_are_files() {
    let dir = scratch("arguments");
    let (main, other) = ("fn main() -> u8 { 7 } fn f(x: u8) { assert x > 1; }", "fn g() { }");
    write(&dir, &[("a.troth", main), ("b.troth", other), ("B.TROTH", "fn h() { }"), ("plain", main)]);
    for (args, code, text) in [
        ("run a.troth", 0, "7\n"),
        ("run plain b.troth", 0, "7\n"),
        ("run a.troth b.troth main", 0, "7\n"),
        ("check a.troth b.troth c.troth", 2, "can't read c.troth"),
        ("check a.troth plain", 2, "usage"),
        ("check a.troth --json b.troth", 2, "usage"),
        ("prove a.troth --json b.troth", 2, "usage"),
        ("prove --json a.troth b.troth", 2, "usage"),
        ("prove a.troth --evidence ev b.troth", 2, "usage"),
        ("tree a.troth main b.troth", 2, "usage"),
        ("serve a.troth --partial b.troth", 2, "usage"),
        ("build a.troth out b.troth", 2, "usage"),
        ("build a.troth out --no-copies b.troth", 2, "usage"),
        ("build --no-copies a.troth", 2, "usage"),
        // Somebody forgot the name of the program.
        ("build a.troth b.troth", 2, "b.troth is a source file, and would be lost"),
        ("build --no-copies a.troth b.troth", 2, "b.troth is a source file, and would be lost"),
        ("run a.troth main b.troth", 2, "`main` takes 0 arguments"),
        ("run a.troth f b.troth", 2, "`b.troth` isn't a valid argument"),
        ("contracts a.troth main b.troth", 2, "a.troth has no function `b.troth`"),
        ("contracts a.troth b.troth", 2, "usage"),
        // The name of a program can start with a dot, as before. That it isn't proved shows that `.troth` isn't read.
        ("build a.troth .troth", 1, "a.troth: NOT verified"),
        // Values of options.
        ("prove b.troth --approved a.troth", 1, "a.troth:1:"),
    ] {
        let (found, out, err) = troth(&dir, args);
        assert!(found == code && (out.clone() + &err).contains(text), "{args}: {found}\n{out}{err}");
    }
    assert!(troth(&dir, "check a.troth B.TROTH").1.contains("a.troth + B.TROTH: ok"));
    assert!(!dir.join("ev").exists());
    // A name that could change what a message looks like, in any place.
    let bad = "b\u{1b}[31m.troth";
    write(&dir, &[(bad, other)]);
    for args in [
        format!("check a.troth {bad}"),
        format!("prove {bad} a.troth"),
        format!("prove a.troth b.troth {bad} --json"),
        format!("build a.troth {bad}"),
        format!("build a.troth {bad} --no-copies"),
    ] {
        let (code, out, err) = troth(&dir, &args);
        assert!(
            code == 2 && err.starts_with("the file name \"b\\u{1b}[31m.troth\" has control"),
            "{out}{err}"
        );
        assert!(!(out + &err).contains('\u{1b}'));
    }
    std::fs::remove_dir_all(dir).unwrap();
}
