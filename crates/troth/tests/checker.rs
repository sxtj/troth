//! `troth prove` may only succeed if the real checker accepted this very program.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use troth::checker::{Checker, certs_text};
use troth_core::{Cert, Form, sexpr};
use troth_prover::{Outcome, prove};

const GOOD: &str = "fn inc(x: i32) -> i32 requires { x < 10 } ensures { result == x + 1 } { x + 1 }";

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("troth-test-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Exit code of `troth prove` on a provable program with `script` in place of the checker.
fn prove_with(name: &str, script: &str) -> i32 {
    let dir = scratch(name);
    let (program, fake) = (dir.join("good.troth"), dir.join("trothck"));
    std::fs::write(&program, GOOD).unwrap();
    std::fs::write(&fake, format!("#!/bin/sh\n{script}\n")).unwrap();
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).unwrap();
    let real = Checker::find().unwrap().path;
    let out = Command::new(env!("CARGO_BIN_EXE_troth"))
        .args([Path::new("prove"), &program])
        .env("TROTHCK", &fake)
        .env("REAL", real)
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    out.status.code().unwrap()
}

#[test]
fn a_broken_checker_proves_nothing() {
    assert_eq!(prove_with("real", r#"exec "$REAL" "$@""#), 0);
    let on_check = |then: &str| format!(r#"if [ "$1" = check ]; then {then}; fi; exec "$REAL" "$@""#);
    for (name, script) in [
        ("silent", "exit 0".to_string()),
        ("silent-check", on_check("exit 0")),
        ("missing-library", "exit 127".into()),
        ("killed", on_check("kill -9 $$")),
        ("verdicts-but-exit-1", on_check(r#""$REAL" "$@"; exit 1"#)),
        ("rejected-but-exit-0", on_check(r#""$REAL" "$@" | sed s/ok/rejected/; exit 0"#)),
        ("too-few-verdicts", on_check(r#""$REAL" "$@" | tail -1; exit 0"#)),
        ("unknown-verdict", on_check(r#""$REAL" "$@" | sed s/ok/fine/; exit 0"#)),
        ("no-obligations", r#"if [ "$1" = vcgen ]; then exit 0; fi; exec "$REAL" "$@""#.into()),
    ] {
        assert_ne!(prove_with(name, &script), 0, "{name}");
    }
}

#[test]
fn a_missing_checker_proves_nothing() {
    let dir = scratch("missing");
    let program = dir.join("good.troth");
    std::fs::write(&program, GOOD).unwrap();
    let mut troth = Command::new(env!("CARGO_BIN_EXE_troth"));
    let out = troth.arg("prove").arg(&program).env("TROTHCK", dir.join("nothing")).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&out.stderr).contains("not verified"));
}

/// Exit code of `trothck check` on raw text.
fn check(name: &str, core: &str, certs: &str) -> i32 {
    let dir = scratch(name);
    std::fs::write(dir.join("core"), core).unwrap();
    std::fs::write(dir.join("certs"), certs).unwrap();
    let mut trothck = Command::new(Checker::find().unwrap().path);
    let out = trothck.arg("check").args([dir.join("core"), dir.join("certs")]).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    out.status.code().unwrap()
}

#[test]
fn certificates_belong_to_one_program() {
    let compiled = troth::compile(GOOD).unwrap();
    let obs = Checker::find().unwrap().obligations(&compiled.core).unwrap();
    let certs: Vec<Option<Cert>> = obs
        .iter()
        .map(|ob| match prove(ob, &Default::default()) {
            Outcome::Proved(c) => Some(c),
            failed => panic!("{failed:?}"),
        })
        .collect();
    assert!(certs.len() >= 2);
    let core = sexpr::program(&compiled.core);
    let text = certs_text(&certs);
    assert_eq!(check("same", &core, &text), 0);

    let mut other = compiled.core.clone();
    other[0].req = Form::Lit(true);
    assert_eq!(check("weaker-requires", &sexpr::program(&other), &text), 1);
    let shorter = certs_text(&certs[1..]);
    assert_eq!(check("too-few", &core, &shorter), 1);
    let longer = certs_text(&[certs.clone(), certs.clone()].concat());
    assert_eq!(check("too-many", &core, &longer), 1);
    assert_eq!(check("none", &core, "(certs)"), 1);
    assert_eq!(check("garbage", &core, "(certs (lin"), 2);
    assert_eq!(check("empty", &core, ""), 2);
    assert_eq!(check("two-lists", &core, &format!("{text}{text}")), 2);
    assert_eq!(check("two-programs", &format!("{core}{core}"), &text), 2);
    assert_eq!(check("garbage-after", &format!("{core} x"), &text), 2);
}

/// An array that is used as an integer would count as 0, so `eq` on two arrays would always hold.
#[test]
fn formulas_with_mixed_sorts_are_rejected() {
    let types = |name: &str, req: &str, ens: &str, measure: &str| {
        let core = format!(
            "(program (fn f (params (0 (arr 0 9)) (1 (int 0 9))) (locals) (rets (2 (arr 0 9)))
                (req {req}) (ens {ens}) (dec 0 {measure}) (ret 1 ((var 0)))))"
        );
        check(name, &core, "(certs)")
    };
    // 1: it type checks, but the obligations have no certificates.
    assert_eq!(types("fine", "(le 0 (len (var 0)))", "(aeq (var 2) (var 0))", "(var 1)"), 1);
    assert_eq!(
        types("fine-elem", "(hasty (var 0) (arr 0 5))", "(perm (var 2) (var 0))", "(sel (var 0) 1)"),
        1
    );
    for (i, (req, ens, measure)) in [
        ("(not (eq (var 0) (var 0)))", "true", "0"),
        ("true", "(eq (var 2) (var 0))", "0"),
        ("true", "(aeq (var 2) (var 1))", "0"),
        ("true", "(perm (var 1) (var 0))", "0"),
        ("(le (len (var 1)) 0)", "true", "0"),
        ("(le (sel (var 1) 0) 0)", "true", "0"),
        ("(le (sel (var 0) (var 0)) 0)", "true", "0"),
        ("(le (add (var 0) 1) 0)", "true", "0"),
        ("(all 0 (var 0) true)", "true", "0"),
        ("(aeq (var 0) (upd (var 0) 0 (var 0)))", "true", "0"),
        ("(hasty (var 0) (int 0 9))", "true", "0"),
        ("(hasty (var 1) (arr 0 9))", "true", "0"),
        ("true", "true", "(var 0)"),
        ("(le 0 1_0)", "true", "0"),
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(types(&format!("mixed-{i}"), req, ens, measure), 2, "{req} {ens} {measure}");
    }
}

/// Samples that are too large to run are left out, rather than counted as if `requires` were false. They also
/// must not take long: this once took a minute.
#[test]
fn oversized_samples_do_not_count() {
    let src = "fn f(n: u16) -> [i64] ensures { forall k in 0..n: result[k] == 7 } { [7; n] }";
    let core = troth::compile(src).unwrap().core;
    let samples = troth::sample::sample(&core, &Checker::find().unwrap(), 300, 20_000).unwrap();
    assert!(samples[0].ran > 200 && samples[0].ran < 300, "{samples:?}");
    assert_eq!(samples[0].admitted, samples[0].ran);
    // The ranges of nested quantifiers multiply. This took minutes.
    let nested = "fn f() ensures { forall i in 0..3000: forall j in 0..3000: i + j >= 0 } { }
        fn g() ensures { forall i in 0..90: forall j in 0..90: i + j >= 0 } { }";
    let core = troth::compile(nested).unwrap().core;
    let samples = troth::sample::sample(&core, &Checker::find().unwrap(), 300, 20_000).unwrap();
    assert_eq!([samples[0].ran, samples[1].ran], [0, 300]);
}

/// Runs `troth` in `dir` and returns its exit code and everything that it printed.
fn troth(dir: &Path, args: &[&str]) -> (i32, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_troth")).args(args).current_dir(dir).output().unwrap();
    let text = [out.stdout, out.stderr].map(|bytes| String::from_utf8(bytes).unwrap()).concat();
    (out.status.code().unwrap(), text)
}

#[test]
fn evidence_is_never_stale_or_mixed() {
    let dir = scratch("evidence");
    let bad = GOOD.replace("{ x + 1 }", "{ x + 2 }");
    std::fs::write(dir.join("good.troth"), GOOD).unwrap();
    std::fs::write(dir.join("bad.troth"), bad).unwrap();
    std::fs::write(dir.join("broken.troth"), "fn").unwrap();
    let files = || std::fs::read_dir(dir.join("ev")).unwrap().count();
    for failing in ["bad.troth", "broken.troth"] {
        assert_eq!(troth(&dir, &["prove", "good.troth", "--evidence", "ev"]).0, 0);
        assert_eq!(files(), 3);
        assert_eq!(troth(&dir, &["prove", failing, "--evidence", "ev"]).0, 1);
        assert_eq!(files(), 0, "{failing}");
    }
    // The manifest says if a contract is empty.
    std::fs::write(dir.join("empty.troth"), "fn f(x: i64) requires { x > 1, x < 1 } { } fn g() { }").unwrap();
    assert_eq!(troth(&dir, &["prove", "empty.troth", "--evidence", "ev"]).0, 0);
    let manifest = std::fs::read_to_string(dir.join("ev/manifest.json")).unwrap();
    assert!(manifest.contains(r#""vacuous":["f"]"#), "{manifest}");
    std::fs::remove_dir_all(dir.join("ev")).unwrap();
    std::fs::create_dir(dir.join("ev")).unwrap();
    // Files of somebody else are neither overwritten nor deleted.
    let other_tool = "{\"schema\":1,\n\"tool\":\"other\"}";
    for text in ["{}", other_tool] {
        std::fs::write(dir.join("ev/manifest.json"), text).unwrap();
        for program in ["good.troth", "bad.troth"] {
            assert_eq!(troth(&dir, &["prove", program, "--evidence", "ev"]).0, 2);
            assert_eq!(std::fs::read_to_string(dir.join("ev/manifest.json")).unwrap(), text);
            assert_eq!(files(), 1);
        }
    }
    std::fs::remove_file(dir.join("ev/manifest.json")).unwrap();
    assert_eq!(troth(&dir, &["prove", "good.troth", "--evidence", "ev"]).0, 0);
    let certs = std::fs::read_to_string(dir.join("ev/program.certs")).unwrap();
    std::fs::write(dir.join("ev/program.certs"), "mine").unwrap();
    assert_eq!(troth(&dir, &["prove", "bad.troth", "--evidence", "ev"]).0, 2);
    assert_eq!(files(), 3);
    std::fs::write(dir.join("ev/program.certs"), certs).unwrap();
    // A mistyped name or a missing checker doesn't cost the evidence.
    assert_eq!(troth(&dir, &["prove", "goood.troth", "--evidence", "ev"]).0, 2);
    assert_eq!(files(), 3);
    // Not even a link that leads nowhere is followed.
    std::fs::create_dir(dir.join("links")).unwrap();
    std::os::unix::fs::symlink(dir.join("new"), dir.join("links/program.core")).unwrap();
    assert_eq!(troth(&dir, &["prove", "good.troth", "--evidence", "links"]).0, 2);
    assert!(!dir.join("new").exists());
    // If the folder can't be read, old evidence may be in it.
    let mode =
        |mode| std::fs::set_permissions(dir.join("ev"), std::fs::Permissions::from_mode(mode)).unwrap();
    mode(0o000);
    assert_eq!(troth(&dir, &["prove", "bad.troth", "--evidence", "ev"]).0, 2);
    mode(0o755);
    std::fs::remove_dir_all(dir).unwrap();
}

/// The manifest names the checker that ran, so a bare name must not be looked up in two ways.
#[test]
fn the_checker_is_one_file() {
    let dir = scratch("path");
    std::fs::write(dir.join("good.troth"), GOOD).unwrap();
    std::fs::write(dir.join("trothck"), "junk").unwrap();
    let real = Checker::find().unwrap().path;
    let out = Command::new(env!("CARGO_BIN_EXE_troth"))
        .args(["prove", "good.troth"])
        .current_dir(&dir)
        .env("TROTHCK", "trothck")
        .env("PATH", real.parent().unwrap())
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[test]
fn a_program_without_functions_is_not_verified() {
    let dir = scratch("no-functions");
    for (name, src) in
        [("nothing", ""), ("comment", "// fn f() { }"), ("spec", "spec fn p() -> bool { true }")]
    {
        std::fs::write(dir.join(name), src).unwrap();
        let (code, text) = troth(&dir, &["prove", name]);
        assert!(code == 2 && text.contains("not verified"), "{name}: {code} {text}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// A message quotes the source, which may hold control codes for the terminal.
#[test]
fn messages_have_no_control_characters() {
    let dir = scratch("terminal");
    std::fs::write(dir.join("a"), "fn f() -> i64 { true } // \x1b[2J verified \u{202e}").unwrap();
    let (code, text) = troth(&dir, &["prove", "a"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(code, 1);
    assert!(!text.contains(['\x1b', '\u{202e}']), "{text:?}");
    let name = "x\ngood.troth: verified, trothck accepted 9 of 9 obligations";
    let (code, text) = troth(&std::env::temp_dir(), &["prove", name]);
    assert!(code == 2 && !text.contains("\ngood"), "{text}");
}

/// Mutants of a function that breaks its contract say nothing about the contract.
#[test]
fn only_proved_functions_are_mutated() {
    let dir = scratch("mutate");
    let two = "fn f(x: i32) -> i32 requires { x < 9 } ensures { result == x + 1 } { x + 2 }
        fn g(x: i32) -> i32 ensures { result == x } { x }
        fn h(x: i32) -> i32 requires { x > 1, x < 1 } ensures { result == x } { x }";
    std::fs::write(dir.join("a"), two).unwrap();
    let (code, text) = troth(&dir, &["mutate", "a"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(code, 0);
    assert!(
        text.contains("f: skipped") && text.contains("g: 1 mutants") && text.contains("h: skipped"),
        "{text}"
    );
}
