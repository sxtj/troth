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
