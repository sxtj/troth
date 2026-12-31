//! `troth prove` may only succeed if the real checker accepted this very program.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use troth::checker::{Checker, certs_text};
use troth::limits::Limits;
use troth_core::source::{self, Spec};
use troth_core::{Cert, Ob, sexpr};
use troth_prover::{Outcome, prove};

const GOOD: &str = "fn inc(x: i32) -> i32 requires { x < 10 } ensures { result == x + 1 } { x + 1 }";

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("troth-test-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Another process writes it. If this one did, a child that another test starts just then could hold it open, and Linux wouldn't run it.
fn write_script(path: &Path, text: &str) {
    let write = r#"printf %s "$1" > "$0" && chmod 755 "$0""#;
    assert!(Command::new("sh").args(["-c", write]).arg(path).arg(text).status().unwrap().success());
}

/// Exit code of `troth prove` on a provable program with `script` in place of the checker.
fn prove_with(name: &str, script: &str) -> i32 {
    let dir = scratch(name);
    let (program, fake) = (dir.join("good.troth"), dir.join("trothck"));
    std::fs::write(&program, GOOD).unwrap();
    write_script(&fake, &format!("#!/bin/sh\n{script}\n"));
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
        ("knows-too-much", r#""$REAL" "$@" | sed 's/same 0/same 9/'"#.into()),
        ("in-full", r#"if [ "$1" = vcgen ]; then shift 2; set -- vcgen "$@"; fi; exec "$REAL" "$@""#.into()),
        ("unknown-function", r#""$REAL" "$@" | sed 's/^(ob 0/(ob 99/'"#.into()),
        ("other-label", r#""$REAL" "$@" | sed 's/^(ob 0 [0-9]*/(ob 0 1/'"#.into()),
        ("unknown-label", r#""$REAL" "$@" | sed 's/^(ob 0 [0-9]*/(ob 0 99999/'"#.into()),
    ] {
        // 101 is a panic.
        assert!(![0, 101].contains(&prove_with(name, &script)), "{name}");
    }
}

/// If everything that it prints agrees, nobody notices the lie, but `troth` has to print something.
#[test]
fn labels_that_do_not_exist() {
    let dir = scratch("labels");
    let (program, fake) = (dir.join("bad.troth"), dir.join("trothck"));
    std::fs::write(&program, GOOD.replace("x < 10", "true")).unwrap();
    let both = r#""$REAL" "$@" > "$0.out"; code=$?; sed -E 's/^\((ob|verdict) 0 [0-9]+/(\1 0 99999/' "$0.out"; exit $code"#;
    write_script(&fake, &format!("#!/bin/sh\n{both}\n"));
    for json in [None, Some("--json")] {
        let mut troth = Command::new(env!("CARGO_BIN_EXE_troth"));
        let troth = troth.arg("prove").arg(&program).args(json).env("TROTHCK", &fake);
        let out = troth.env("REAL", Checker::find().unwrap().path).output().unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.code() == Some(1) && text.contains("overflow"), "{text}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// `vcgen --short` leaves out what the obligation before has. What `troth` makes of it is what `vcgen` prints. Its name comes from that text too.
#[test]
fn short_obligations_are_the_same() {
    let checker = Checker::find().unwrap();
    let dir = scratch("short");
    let long = "fn f(a: [i64]) -> i64 requires { a.len() > 3, a[0] < 9 } ensures { result < 10, result < 9 }
        { if a[1] > a[2] { a[1 / a[2]] } else { a[0] } } fn g() { } fn h(x: u8) -> u8 { x + 1 }";
    let matching = include_str!("../../../examples/loops/matching.troth");
    for src in [GOOD, long, matching, include_str!("../../../examples/sort.troth")] {
        let tree = troth::compile(src).unwrap().tree;
        std::fs::write(dir.join("tree"), source::program(&tree)).unwrap();
        let full = Command::new(&checker.path).arg("vcgen").arg(dir.join("tree")).output().unwrap().stdout;
        let full = String::from_utf8(full).unwrap();
        let full = full.lines().map(|l| Ob::read(&sexpr::parse(l).unwrap()[0]).unwrap());
        let short: Vec<_> = checker.vcgen(&tree).unwrap().iter().unwrap().map(Result::unwrap).collect();
        assert_eq!(short.len(), full.clone().count(), "{src}");
        for (ob, full) in short.into_iter().zip(full) {
            let known: String = full.hyps.iter().chain([&full.goal]).map(|p| format!("{p}\n")).collect();
            assert_eq!(ob.id, format!("{}-{}", full.kind, &troth::sha256::hex(known.as_bytes())[..12]));
            assert!(ob.ob() == full);
        }
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// One that closes its output and goes on, and one that leaves its output to a process that goes on.
#[test]
fn a_checker_that_only_seems_to_end_is_stopped() {
    let dir = scratch("seems");
    let path = dir.join("trothck");
    let tree = troth::compile(GOOD).unwrap().tree;
    for script in ["exec >&- 2>&-; exec sleep 20", "sleep 20 & exit 0"] {
        write_script(&path, &format!("#!/bin/sh\n{script}\n"));
        let limits = Limits { memory: 1 << 40, time: Duration::from_secs(1) };
        let start = Instant::now();
        let error = Checker { path: path.clone(), limits }.obligations(&tree).unwrap_err();
        assert!(
            error.contains("ran for more than 1 s") && start.elapsed().as_secs() < 15,
            "{script}: {error}"
        );
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// A checker that writes its process number to the file `pid` and then sleeps.
fn sleeper(dir: &Path) -> PathBuf {
    let path = dir.join("trothck");
    let script =
        format!("#!/bin/sh\necho $$ > '{0}/new' && mv '{0}/new' '{0}/pid'\nexec sleep 60\n", dir.display());
    write_script(&path, &script);
    path
}

/// The limits are so small that the test doesn't need much memory or time itself.
#[test]
fn a_checker_that_exceeds_the_limits_is_stopped() {
    let dir = scratch("limits");
    let path = sleeper(&dir);
    let tree = troth::compile(GOOD).ok().unwrap().tree;
    let much = Duration::from_secs(1000);
    for (memory, time, message) in
        [(1, much, "used more than"), (1 << 40, Duration::from_millis(1), "ran for more than")]
    {
        let start = Instant::now();
        let checker = Checker { path: path.clone(), limits: Limits { memory, time } };
        let error = checker.obligations(&tree).unwrap_err();
        assert!(error.contains(message), "{error}");
        assert!(start.elapsed().as_secs() < 30);
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_checker_that_dies_silently_is_reported() {
    let dir = scratch("dies");
    let path = dir.join("trothck");
    write_script(&path, "#!/bin/sh\nkill -9 $$\n");
    let error =
        Checker { path, ..Checker::find().unwrap() }.obligations(&troth::compile(GOOD).ok().unwrap().tree);
    std::fs::remove_dir_all(dir).unwrap();
    assert!(error.as_ref().is_err_and(|e| e.contains("signal: 9")), "{error:?}");
}

/// Files of a `troth` that was killed together with its watcher stay, and its process number is used again some day.
#[test]
fn files_of_an_earlier_process_are_no_obstacle() {
    let dir = scratch("stale");
    let program = dir.join("good.troth");
    std::fs::write(&program, GOOD).unwrap();
    let mut sh = Command::new("sh");
    sh.args(["-c", r#"mkdir "$TMPDIR/troth-$$-0" && exec "$0" prove "$1""#]);
    let out = sh.arg(env!("CARGO_BIN_EXE_troth")).arg(&program).env("TMPDIR", &dir).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
}

/// No signal that ends `troth` may leave `trothck` or its files behind, not even one that it can't handle.
#[test]
fn killing_troth_stops_the_checker() {
    let alive =
        |pid: &str| Command::new("kill").args(["-0", pid]).stderr(Stdio::null()).status().unwrap().success();
    let wait_until = |what: &str, done: &dyn Fn() -> bool| {
        let start = Instant::now();
        while !done() {
            assert!(start.elapsed().as_secs() < 30, "waited too long until {what}");
            std::thread::sleep(Duration::from_millis(20));
        }
    };
    for signal in ["KILL", "TERM", "INT", "HUP"] {
        let dir = scratch(&format!("signal-{signal}"));
        let program = dir.join("good.troth");
        std::fs::write(&program, GOOD).unwrap();
        let mut troth = Command::new(env!("CARGO_BIN_EXE_troth"));
        let troth = troth.arg("prove").arg(&program).env("TROTHCK", sleeper(&dir)).env("TMPDIR", &dir);
        let mut troth = troth.spawn().unwrap();
        wait_until("the checker runs", &|| dir.join("pid").exists());
        let pid = std::fs::read_to_string(dir.join("pid")).unwrap();
        let pid = pid.trim();
        let files = dir.join(format!("troth-{}-0", troth.id()));
        assert!(alive(pid) && files.exists());
        let kill = Command::new("kill").arg(format!("-{signal}")).arg(troth.id().to_string()).status();
        assert!(kill.unwrap().success());
        assert!(!troth.wait().unwrap().success());
        wait_until("the checker is stopped", &|| !alive(pid));
        wait_until("its files are gone", &|| !files.exists());
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn limits_from_the_environment() {
    let dir = scratch("environment");
    let program = dir.join("good.troth");
    std::fs::write(&program, GOOD).unwrap();
    let path = sleeper(&dir);
    let run = |name: &str, value: &str| {
        let mut troth = Command::new(env!("CARGO_BIN_EXE_troth"));
        let out = troth.arg("prove").arg(&program).env("TROTHCK", &path).env(name, value).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{name}={value}");
        assert!(out.stdout.is_empty());
        String::from_utf8(out.stderr).unwrap()
    };
    // `troth` itself uses more than 1 MB too, so either of the two may be noticed first.
    assert!(run("TROTH_MEMORY_MB", "1").contains("used more than 1 MB"));
    assert!(run("TROTH_SECONDS", "1").contains("ran for more than 1 s"));
    for bad in ["0", "-1", "", "4GB", "1.5", "99999999999999999999"] {
        assert!(run("TROTH_MEMORY_MB", bad).contains("must be a whole number"), "{bad}");
        assert!(run("TROTH_SECONDS", bad).contains("must be a whole number"), "{bad}");
    }
    std::fs::remove_dir_all(dir).unwrap();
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
fn check(name: &str, tree: &str, certs: &str) -> i32 {
    let dir = scratch(name);
    std::fs::write(dir.join("tree"), tree).unwrap();
    std::fs::write(dir.join("certs"), certs).unwrap();
    let mut trothck = Command::new(Checker::find().unwrap().path);
    let out = trothck.arg("check").args([dir.join("tree"), dir.join("certs")]).output().unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    out.status.code().unwrap()
}

#[test]
fn certificates_belong_to_one_program() {
    let compiled = troth::compile(GOOD).unwrap();
    let obs = Checker::find().unwrap().obligations(&compiled.tree).unwrap();
    let certs: Vec<Option<Cert>> = obs
        .iter()
        .map(|ob| match prove(ob, &Default::default()) {
            Outcome::Proved(c) => Some(c),
            failed => panic!("{failed:?}"),
        })
        .collect();
    assert!(certs.len() >= 2);
    let tree = source::program(&compiled.tree);
    let text = certs_text(&certs);
    assert_eq!(check("same", &tree, &text), 0);

    let mut other = compiled.tree.clone();
    other[0].req = Spec::Lit(1);
    assert_eq!(check("weaker-requires", &source::program(&other), &text), 1);
    let shorter = certs_text(&certs[1..]);
    assert_eq!(check("too-few", &tree, &shorter), 1);
    let longer = certs_text(&[certs.clone(), certs.clone()].concat());
    assert_eq!(check("too-many", &tree, &longer), 1);
    assert_eq!(check("none", &tree, "(certs)"), 1);
    assert_eq!(check("garbage", &tree, "(certs (lin"), 2);
    assert_eq!(check("empty", &tree, ""), 2);
    assert_eq!(check("two-lists", &tree, &format!("{text}{text}")), 2);
    assert_eq!(check("two-programs", &format!("{tree}{tree}"), &text), 2);
    assert_eq!(check("garbage-after", &format!("{tree} x"), &text), 2);
}

/// Exit code of `trothck check` on a function `f(a: [0..=9], n: 0..=9) -> [0..=9]`, without certificates. 2 means
/// that it doesn't type check. After it come functions with `&mut` parameters that it can call.
fn check_fn(name: &str, req: &str, ens: &str, measure: &str, body: &str) -> i32 {
    let tree = format!(
        "(program (fn f (params (arr 0 9) (int 0 9)) (muts) (locals (int 0 9) (pair (int 0 9) unit) (sum (int 0 9) (arr 0 9))) (ret (arr 0 9))
            (req {req}) (ens {ens}) (dec 0 {measure}) {body})
            {})",
        ["(int 0 9) (int 0 9)", "(pair (int 0 9) unit) (int 0 9)", "(int 0 10)", "(int 0 8)", "(arr 0 9) (int 0 9)"].map(|muts| format!(
            "(fn g (params (int 0 9)) (muts {muts}) (locals) (ret unit) (req 1) (ens 1) unit)"
        )).concat()
    );
    check(name, &tree, "(certs)")
}

/// An array that is used as an integer would count as 0, so `eq` on two arrays would always hold.
#[test]
fn specifications_with_mixed_types_are_rejected() {
    let types = |name: &str, req, ens, measure| check_fn(name, req, ens, measure, "(var 0)");
    assert_eq!(types("fine", "(le 0 (len (var 0)))", "(same result (var 0))", "(var 1)"), 1);
    assert_eq!(types("fine-elem", "(var 1)", "(perm result (old 0))", "(idx (var 0) 1)"), 1);
    let sums = "(case (inr (pair (inl (var 1)) unit)) 0 (case (fst (arg 0)) (all 0 9 (le (arg 0) (var 1))) (arg 0)))";
    assert_eq!(types("fine-sum", sums, "(same (inl (var 0)) (inr result))", "(var 1)"), 1);
    for (i, (req, ens, measure)) in [
        ("(not (eq (var 0) (var 0)))", "1", "0"),
        ("1", "(eq result (var 0))", "0"),
        ("1", "(same result (var 1))", "0"),
        ("(same (pair 1 unit) 1)", "1", "0"),
        ("(perm (var 1) (var 0))", "1", "0"),
        ("(le (len (var 1)) 0)", "1", "0"),
        ("(le (idx (var 1) 0) 0)", "1", "0"),
        ("(le (idx (var 0) (var 0)) 0)", "1", "0"),
        ("(le (add (var 0) 1) 0)", "1", "0"),
        ("(all 0 (var 0) 1)", "1", "0"),
        ("(var 0)", "1", "0"),
        ("unit", "1", "0"),
        ("(not (var 0))", "1", "0"),
        ("(ite (var 0) 1 1)", "1", "0"),
        ("(fst (var 0))", "1", "0"),
        // Names that nothing stands for.
        ("result", "1", "0"),
        ("(var 2)", "1", "0"),
        ("(old 2)", "1", "0"),
        ("(arg 0)", "1", "0"),
        ("(case (inl 1) (arg 1) 1)", "1", "0"),
        ("(app (case (inl 1) 1 1) (arg 0))", "1", "0"),
        ("(app (arg 1) 1)", "1", "0"),
        ("(all 0 1 (case (inl 1) (bound 1) 1))", "1", "0"),
        ("(case (var 1) 1 1)", "1", "0"),
        ("(case (inl (var 0)) (arg 0) 1)", "1", "0"),
        ("(case (inl (inl 1)) (arg 0) 1)", "1", "0"),
        ("(inl 1)", "1", "0"),
        ("(same (inl 1) 1)", "1", "0"),
        ("(same (inl 1) (inl (var 0)))", "1", "0"),
        ("(eq (inl 1) (inl 1))", "1", "0"),
        ("(bound 0)", "1", "0"),
        ("(all 0 1 (bound 1))", "1", "0"),
        ("(app (var 1) 1)", "1", "0"),
        ("(all 0 1 (app (bound 0) 1))", "1", "0"),
        ("1", "1", "(var 0)"),
        ("1", "1", "(le 0 1)"),
        ("1", "1", "(ite (var 1) 1 2)"),
        ("(le 0 1_0)", "1", "0"),
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(types(&format!("mixed-{i}"), req, ens, measure), 2, "{req} {ens} {measure}");
    }
}

/// `troth` doesn't produce these, but the checker must not depend on that.
#[test]
fn ill_typed_code_is_rejected() {
    let code = |name: &str, body: &str| check_fn(name, "1", "1", "0", &format!("(seq {body} (var 0))"));
    for (i, body) in [
        "unit",
        "(var 0)",
        "(assign (var 2) 5)",
        "(assign (fst (var 3)) (var 1))",
        "(assign (var 4) (inl (arr 0 9) 1))",
        "(assign (var 4) (inr (int 0 9) (var 0)))",
        "(case unit (var 4) (var 2) (var 0) unit (assign (var 2) 1))",
        "(call 0 (pair (var 0) (pair 1 unit)) unit)",
        "(call 1 (pair (var 1) unit) (pair (var 1) (pair (fst (var 3)) unit)))",
        "(call 2 (pair 5 unit) (pair (var 3) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (var 0) 1) (pair (elem (var 0) 2) unit)))",
        "(call 1 (pair (div 0 9 (pair 1 (var 1))) unit) (pair (elem (var 0) 1) (pair (var 2) unit)))",
        // Always a fault, but not one of types.
        "(call 1 (pair 5 unit) (pair (elem (var 0) 1) (pair (elem (var 0) 1) unit)))",
    ]
    .iter()
    .enumerate()
    {
        assert_ne!(code(&format!("code-fine-{i}"), body), 2, "{body}");
    }
    for (i, body) in [
        "(assign (var 0) 5)",
        // A literal that doesn't fit the variable.
        "(assign (var 2) 10)",
        "(assign (var 5) 1)",
        "(assign (var 4) 1)",
        "(assign (var 4) (inl (int 0 9) 1))",
        "(assign (var 4) (inl (arr 0 9) (var 0)))",
        "(assign (var 4) (inr (int 0 9) 1))",
        "(assign (var 4) (inl (arr 0 9) 10))",
        "(case unit (var 1) unit unit unit unit)",
        "(case unit (var 4) (var 0) (var 0) unit unit)",
        "(case unit (var 4) (var 2) (var 2) unit unit)",
        "(case unit (var 4) (var 2) unit unit unit)",
        "(case unit (var 4) (var 2) (var 5) unit unit)",
        "(case unit (var 4) (var 2) (var 0) unit 1)",
        "(case (int 0 9) (var 4) (var 2) (var 0) unit 1)",
        "(eq (pair (var 4) (var 4)))",
        "(and (var 4) 1)",
        "(inl unit)",
        "(assign (fst (var 2)) 1)",
        "(assign (pair (var 2) unit) (pair 1 1))",
        "(store (var 2) (pair 0 1))",
        "(store (var 0) (pair 0 10))",
        "(store (var 0) 1)",
        "(add 0 9 (pair (var 0) 1))",
        "(add 0 9 1)",
        "(eq (pair (var 0) (var 0)))",
        "(len (var 1))",
        "(idx (pair (var 1) 0))",
        "(fill 0 9 (pair (var 0) 1))",
        "(collect 0 9 unit)",
        "(collect 0 9 (pair (var 0) unit))",
        "(pick (1) (pair 1 unit))",
        "(ite unit (var 0) unit unit)",
        "(ite unit 1 2 unit)",
        "(ret unit unit)",
        "(ret (arr 0 9) (var 1))",
        "(call 6 unit unit)",
        "(call 0 (pair (var 0) unit) unit)",
        "(call 0 (pair (var 1) (pair (var 0) unit)) unit)",
        "(call 0 (pair (var 0) (pair 1 unit)) (pair (var 2) unit))",
        "(call 1 (pair 5 unit) unit)",
        "(call 1 (pair 5 unit) (pair (var 1) unit))",
        "(call 1 (pair 5 unit) (pair (var 1) (pair (var 2) (pair (fst (var 3)) unit))))",
        "(call 1 (pair 5 unit) (pair (var 1) (pair (var 9) unit)))",
        "(call 1 (pair 5 unit) (pair (var 1) (pair (var 0) unit)))",
        // Places that overlap.
        "(call 1 (pair 5 unit) (pair (var 1) (pair (var 1) unit)))",
        "(call 1 (pair 5 unit) (pair (fst (var 3)) (pair (fst (var 3)) unit)))",
        "(call 2 (pair 5 unit) (pair (var 3) (pair (fst (var 3)) unit)))",
        "(call 5 (pair 5 unit) (pair (var 0) (pair (elem (var 0) 1) unit)))",
        // A place that holds the index of another one.
        "(call 1 (pair 5 unit) (pair (elem (var 0) 1) (pair (var 1) unit)))",
        "(call 1 (pair 5 unit) (pair (var 1) (pair (elem (var 0) 1) unit)))",
        "(call 2 (pair 5 unit) (pair (var 3) (pair (elem (var 0) 3) unit)))",
        // Elements of other things, or with other indices.
        "(call 1 (pair 5 unit) (pair (elem (var 1) 2) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (var 0) 0) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (var 0) 3) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (var 0) 9) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (var 9) 1) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (elem (var 0) 1) 1) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (elem (pair (var 0) unit) 1) (pair (var 2) unit)))",
        "(call 1 (pair 5 unit) (pair (fst (elem (var 0) 1)) (pair (var 2) unit)))",
        // Only a call can have elements.
        "(assign (elem (var 0) 1) 5)",
        "(assign (pair (elem (var 0) 1) unit) (pair 5 unit))",
        "(store (elem (var 0) 1) (pair 0 1))",
        "(case unit (var 4) (elem (var 0) 1) (var 0) unit unit)",
        // The parameter is wider and narrower than the variable.
        "(call 3 (pair 5 unit) (pair (elem (var 0) 1) unit))",
        "(call 4 (pair 5 unit) (pair (elem (var 0) 1) unit))",
        "(call 3 (pair 5 unit) (pair (var 1) unit))",
        "(call 4 (pair 5 unit) (pair (var 1) unit))",
        "(loop (var 0) 1 unit)",
        "(loop (call 0 (pair (var 0) (pair 1 unit)) unit) 1 unit)",
        "(assert (var 0))",
        "(assert unit)",
        "(and 1 (var 0))",
        "(fst 1)",
        "(var 5)",
        "(sum 1 2)",
    ]
    .iter()
    .enumerate()
    {
        assert_eq!(code(&format!("code-{i}"), body), 2, "{body}");
    }
}

/// The same for arrays of structs. `R` is a struct with two integers and an empty struct, and `S` an enum.
#[test]
fn ill_typed_elements_are_rejected() {
    let types = [
        ("R", "(pair (int 0 9) (pair (int 0 9) (pair unit unit)))"),
        ("S", "(sum (int 0 9) (pair (int 0 9) unit))"),
        ("I", "(int 0 9)"),
    ];
    let check_fn = |name: &str, req: &str, body: &str| {
        let muts = ["R R", "I I", "R I", "(pair unit unit)", "(rows R) I", "S"];
        let functions = muts
            .map(|muts| format!("(fn g (params I) (muts {muts}) (locals) (ret unit) (req 1) (ens 1) unit)"));
        let tree = format!(
            "(program (fn f (params (rows R) I (rows S) (arr 0 9) (rows R)) (muts) (locals R I S) (ret unit)
                (req {req}) (ens 1) (dec 0 0) (seq {body} unit)) {})",
            functions.concat()
        );
        check(name, &types.iter().fold(tree, |tree, (name, ty)| tree.replace(name, ty)), "(certs)")
    };
    let mut wrong = vec![];
    let mut n = 0;
    let mut expect = |accepted: bool, req: &str, body: &str| {
        n += 1;
        if (check_fn(&format!("elements-{n}"), req, body) != 2) != accepted {
            wrong.push(format!("{req} {body}: accepted should be {accepted}"));
        }
    };
    for req in [
        "(perm (var 0) (old 4))",
        "(perm (var 2) (var 2))",
        "(perm (var 3) (var 3))",
        "(same (var 0) (var 4))",
    ] {
        expect(true, req, "unit");
    }
    for req in [
        // Tables with two columns, and with three.
        "(perm (var 0) (var 2))",
        "(perm (var 0) (var 3))",
        "(perm (var 3) (var 0))",
        "(perm (var 0) (var 1))",
        "(perm (row R (var 0) 0) (row R (var 0) 0))",
        "(same (var 0) (var 2))",
        "(row S (var 0) 0)",
    ] {
        expect(false, req, "unit");
    }
    let call = |f: usize, places: &[&str]| {
        format!(
            "(call {f} (pair 5 unit) {}unit{})",
            places.iter().map(|p| format!("(pair {p} ")).collect::<String>(),
            ")".repeat(places.len())
        )
    };
    for (f, places) in [
        (1, &["(elem (var 0) 1)", "(var 5)"][..]),
        (1, &["(elem (var 0) 1)", "(elem (var 0) 6)"]),
        (1, &["(elem (var 0) 1)", "(elem (var 0) 1)"]),
        // Different parts of the same element.
        (2, &["(elem (var 0) 1 (0))", "(elem (var 0) 1 (1 0))"]),
        (3, &["(elem (var 0) 1)", "(elem (var 0) 6 (0))"]),
        (3, &["(elem (var 0) 1)", "(elem (var 3) 1)"]),
        (3, &["(elem (var 0) 1)", "(elem (var 3) 1 ())"]),
        (5, &["(var 0)", "(elem (var 4) 1 (0))"]),
        (6, &["(elem (var 2) 1)"]),
    ] {
        expect(true, "1", &call(f, places));
    }
    for (f, places) in [
        // Parts of another type, and parts that don't exist.
        (1, &["(elem (var 0) 1 (0))", "(var 5)"][..]),
        (1, &["(elem (var 2) 1)", "(var 5)"]),
        (2, &["(elem (var 0) 1)", "(var 6)"]),
        (2, &["(elem (var 0) 1 (1))", "(var 6)"]),
        (2, &["(elem (var 0) 1 (0 0))", "(var 6)"]),
        (2, &["(elem (var 0) 1 (1 1 0))", "(var 6)"]),
        (2, &["(elem (var 3) 1 (0))", "(var 6)"]),
        (2, &["(elem (var 0) 1 (2))", "(var 6)"]),
        // The payload of an enum.
        (2, &["(elem (var 2) 1 (0))", "(var 6)"]),
        // Nothing would check the index.
        (4, &["(elem (var 0) 1 (1 1))"]),
        // The array itself, its index, and other things as index or array.
        (5, &["(var 0)", "(elem (var 0) 1 (0))"]),
        (3, &["(elem (var 0) 6)", "(var 6)"]),
        (3, &["(elem (var 0) 0)", "(var 6)"]),
        (3, &["(elem (var 0) 5)", "(var 6)"]),
        (3, &["(elem (var 5) 1)", "(var 6)"]),
        (3, &["(elem (var 9) 1)", "(var 6)"]),
        (3, &["(elem (elem (var 0) 1) 1)", "(var 6)"]),
        (2, &["(fst (elem (var 0) 1))", "(var 6)"]),
    ] {
        expect(false, "1", &call(f, places));
    }
    for body in [
        "(assign (var 0) (collectrows R (pair (var 5) (pair (row (pair (var 0) 0)) unit))))",
        "(assign (var 2) (collectrows S (pair (inl (pair (int 0 9) unit) 3) (pair (var 7) unit))))",
        // Another kind of array of integers, which the compiler doesn't use.
        "(collectrows I (pair 1 unit))",
        "(assign (var 0) (fillrows R (pair (var 5) 3)))",
        "(storerow (var 0) () (pair 0 (var 5)))",
        "(storerow (var 0) (1 0) (pair 0 9))",
        "(storerow (var 2) () (pair 0 (var 7)))",
    ] {
        expect(true, "1", body);
    }
    for body in [
        "(collectrows S (pair (var 5) unit))",
        "(collectrows R (pair (var 5) (pair 1 unit)))",
        "(collectrows R (var 5))",
        "(collectrows R unit)",
        "(collectrows unit (pair unit unit))",
        "(collectrows (rows R) (pair (var 0) unit))",
        "(collectrows (pair I (arr 0 9)) (pair (pair 1 (var 3)) unit))",
        "(assign (var 2) (collectrows R (pair (var 5) unit)))",
        "(fillrows S (pair (var 5) 3))",
        "(storerow (var 0) (1 1) (pair 0 (pair unit unit)))",
        "(storerow (var 0) (0) (pair 0 (var 5)))",
        "(storerow (var 2) (0) (pair 0 5))",
        "(storerow (var 2) () (pair 0 (var 5)))",
        "(assign (elem (var 0) 1) (var 5))",
        "(assign (elem (var 0) 1 (0)) 5)",
    ] {
        expect(false, "1", body);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Samples that are too large to run are left out, rather than counted as if `requires` were false. They also
/// must not take long: this once took a minute.
#[test]
fn oversized_samples_do_not_count() {
    let src = "fn f(n: u16) -> [i64] ensures { forall k in 0..n: result[k] == 7 } { [7; n] }";
    let compiled = troth::compile(src).unwrap();
    let samples = troth::sample::sample(&compiled, &Checker::find().unwrap(), 300, 20_000).unwrap();
    assert!(samples[0].ran > 200 && samples[0].ran < 300, "{samples:?}");
    assert_eq!(samples[0].admitted, samples[0].ran);
    // The ranges of nested quantifiers multiply. This took minutes.
    let nested = "fn f() ensures { forall i in 0..3000: forall j in 0..3000: i + j >= 0 } { }
        fn g() ensures { forall i in 0..90: forall j in 0..90: i + j >= 0 } { }";
    let compiled = troth::compile(nested).unwrap();
    let samples = troth::sample::sample(&compiled, &Checker::find().unwrap(), 300, 20_000).unwrap();
    assert_eq!([samples[0].ran, samples[1].ran], [0, 1]);
}

/// Nobody makes up a sorted list whose length is right, so it has to come from a run.
#[test]
fn samples_come_from_runs() {
    let list = "struct List { items: [Item], len: u64 }
        struct Item { key: i64, id: i64 }
        spec fn sorted(l: List) -> bool {
            l.items.len() == 9 && l.len <= 9 && (forall i in 1..l.len: l.items[i - 1].key < l.items[i].key)
        }
        fn new() -> List ensures { sorted(result) } { List { items: [Item { key: 0, id: 0 }; 9], len: 0 } }
        /// Puts it at the end.
        fn add(l: &mut List, key: i64) -> bool
            requires { sorted(l) }
            ensures { sorted(final(l)), result ==> final(l).len == old(l).len + 1 }
        {
            if l.len < 9 && (l.len == 0 || l.items[l.len - 1].key < key) {
                l.items[l.len] = Item { key: key, id: 7 };
                l.len = l.len + 1;
                last(l, 1) >= 0
            } else {
                false
            }
        }
        fn last(l: List, n: u64) -> i64
            requires { sorted(l), 0 < n, n <= l.len }
            ensures { result == l.items[l.len - n].id }
        { l.items[l.len - n].id }
        fn never(l: List) requires { sorted(l), l.len == 2, l.items[0].key == l.items[1].key } { }";
    let checker = Checker::find().unwrap();
    let samples = |src: &str| {
        let compiled = troth::compile(src).unwrap();
        let inputs = troth::sample::inputs(&compiled, 300);
        let samples = troth::sample::sample(&compiled, &checker, 300, 20_000).unwrap();
        // `interp.rs` finds them, and `trothck` agrees.
        assert_eq!(
            inputs.iter().map(|i| i.fit).collect::<Vec<_>>(),
            samples.iter().map(|s| s.admitted).collect::<Vec<_>>()
        );
        assert_eq!(
            samples,
            troth::sample::sample(&compiled, &checker, 300, 20_000).unwrap(),
            "not the same each time"
        );
        samples
    };
    let good = samples(list);
    assert!(good[1].admitted > 50 && good[2].admitted > 50 && good[1].ran == 300, "{good:?}");
    assert!(good.iter().all(|s| s.counterexample.is_none()), "{good:?}");
    assert_eq!((good[3].ran, good[3].admitted), (300, 0));
    // Only a list with two items shows it.
    let bad = samples(
        &list.replace("result == l.items[l.len - n].id }\n        {", "result >= 0, l.len < 2 }\n        {"),
    );
    assert!(bad[2].counterexample.is_some(), "{bad:?}");

    let dir = scratch("runs");
    std::fs::write(dir.join("a"), list).unwrap();
    let results = ["prove", "mutate"].map(|command| troth(&dir, &[command, "a"]));
    std::fs::remove_dir_all(dir).unwrap();
    let warnings = results[0].1.matches("warning: nothing satisfies `requires`").count();
    assert!(
        results[0].0 == 0 && warnings == 1 && results[0].1.matches("warning").count() == 1,
        "{}",
        results[0].1
    );
    // A mutant of `last` gets the inputs of `last`.
    let killed = results[1].1.lines().find(|l| l.starts_with("last: ")).unwrap();
    assert!(killed.contains("mutants, ") && !killed.contains(" 0 killed"), "{killed}");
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
    // Nor is a manifest deleted that somebody wrote something into.
    let manifest = std::fs::read_to_string(dir.join("ev/manifest.json")).unwrap();
    std::fs::write(
        dir.join("ev/manifest.json"),
        manifest.replace("\"solvers\":[]", "\"solvers\":[\"mine\"]"),
    )
    .unwrap();
    assert_eq!(troth(&dir, &["prove", "bad.troth", "--evidence", "ev"]).0, 2);
    assert_eq!(files(), 3);
    std::fs::write(dir.join("ev/manifest.json"), manifest).unwrap();
    // A mistyped name or a missing checker doesn't cost the evidence.
    assert_eq!(troth(&dir, &["prove", "goood.troth", "--evidence", "ev"]).0, 2);
    assert_eq!(files(), 3);
    // Not even a link that leads nowhere is followed.
    std::fs::create_dir(dir.join("links")).unwrap();
    std::os::unix::fs::symlink(dir.join("new"), dir.join("links/program.tree")).unwrap();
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
    for args in [&["prove", name][..], &["prove", "a", "--evidence", name]] {
        let (code, text) = troth(&std::env::temp_dir(), args);
        assert!(code == 2 && !text.contains("\ngood"), "{text}");
    }
}

/// `verified` can mean less than it seems. The output says when.
#[test]
fn contracts_that_say_nothing_are_noticed() {
    let dir = scratch("warnings");
    let spin = "fn spin() ensures { false } { while true { } }";
    let programs = [
        ("fn f(x: i64) requires { x > 1, x < 1 } { }".into(), "warning: nothing satisfies `requires`"),
        ("fn f(x: i64) requires { x * x == 2 } { }".into(), "warning: no sample satisfies `requires`"),
        (
            format!("{spin} fn f() {{ spin(); prove 1 == 2; }}"),
            "1 didn't finish\n    warning: no sample finished",
        ),
        // It does return, only not soon.
        (
            "fn f() { let mut n: i64 = 1000000000000; while n > 0 decreases n { n = n - 1; } }".into(),
            "1 didn't finish\nf.troth: verified",
        ),
        ("fn f(x: i64) { while x > 0 { } }".into(), "didn't finish\nf.troth: verified"),
        ("fn f(x: i64) requires { x > 0 } { }".into(), "samples satisfy `requires`\nf.troth: verified"),
    ];
    for (src, expected) in programs {
        std::fs::write(dir.join("f.troth"), &src).unwrap();
        let (code, text) = troth(&dir, &["prove", "f.troth"]);
        assert!(code == 0 && text.contains(expected), "{src}\n{text}");
    }
}

/// Each function counts its own obligations, and only the accepted ones as proved.
#[test]
fn counts_only_what_was_accepted() {
    let dir = scratch("counts");
    std::fs::write(
        dir.join("f.troth"),
        "fn f(x: i64) { prove x == x; prove x > 0; } fn g() { prove 1 == 1; }",
    )
    .unwrap();
    let (code, text) = troth(&dir, &["prove", "f.troth"]);
    assert!(code == 1 && text.contains(" 1/2 obligations") && text.contains(" 1/1 obligations"), "{text}");
    assert!(text.contains("accepted 2 of 3 obligations"), "{text}");
}

/// What a failing proof shows is in the words of the source.
#[test]
fn messages_name_the_values_of_the_source() {
    let dir = scratch("messages");
    let types = "struct P { x: i64, on: bool } enum Step { Stop, Go(i64, bool), At(P) }";
    // Each with what the message has to contain, and what it must not contain.
    let programs = [
        (
            "fn f(s: Step) -> Step ensures { result == s } {
                match s { Step::Stop => Step::At(P { x: 1, on: true }), _ => s } }",
            &[
                "to prove: s is Stop ==> result is Stop\n",
                "known: s is Stop ==> result is Stop == 1\n",
                "counterexample: s = Step::Stop: returns Step::At(P { x: 1, on: true }), which breaks",
            ][..],
            // Nothing about what the arms made for themselves.
            &["match"][..],
        ),
        (
            "fn f(s: Step) requires { match s { Step::Stop => false, _ => true } } { match s {
                Step::Go(n, _) => { prove n > 0; }, _ => { } } }",
            &["to prove: 0 < n\n", "known: s isn't Stop\n", "known: match is Go\n"],
            &["?"],
        ),
        // The value on entry has a name after every assignment, also when a loop forgets the value.
        (
            "fn f(mut n: i64) requires { 0 <= n, n < 10 } ensures { old(n) == 4 } { if n > 3 { n = 3; return; } }",
            &[
                "to prove: old(n) == 4\n",
                "known: 3 < old(n)\n",
                "counterexample: n = ",
                ": returns (), which breaks",
            ],
            &["?"],
        ),
        (
            "fn f(mut n: u64) -> u64 requires { n < 9 } ensures { result == 1 } {
                while n > 0 invariant { n <= old(n) } decreases n { n = n - 1; } n }",
            &["to prove: n == 1\n", "known: old(n) < 9\n", "known: n <= old(n)\n", "returns 0, which breaks"],
            &["?"],
        ),
        (
            "fn f(n: &mut u64) requires { n < 9 } ensures { final(n) == 1 } {
                while n > 0 invariant { n <= old(n) } decreases n { n = n - 1; } }",
            &[
                "to prove: final(n) == 1\n",
                "known: old(n) < 9\n",
                "known: final(n) <= old(n)\n",
                "returns (), final(n) = 0, which breaks",
            ],
            &["?"],
        ),
        // Arguments in the order of the source, as `troth run` takes them.
        (
            "fn f(a: &mut bool, b: bool) ensures { !final(a) || !b } { }",
            &["counterexample: a = true, b = true: returns (), final(a) = true, which breaks"],
            &["?"],
        ),
        // An array of structs, from the arrays that core has for its fields.
        (
            "fn f(a: &mut [P], i: u64) requires { a.len() == 1, i < a.len() } ensures { final(a)[i] == old(a)[i] }
                { a[i].x = 3; a[i].on = false; }",
            &[
                "to prove: old(a)[].on{[i] = 0}[i] == old(a)[i].on\n",
                "known: old(a).len() == 1\n",
                "known: old(a)[].on.len() == old(a)[].x.len()\n",
                "counterexample: a = [P { x: ",
                "i = 0: returns (), final(a) = [P { x: 3, on: false }], which breaks",
            ],
            &["array-lengths", "?"],
        ),
        (
            "fn f(x: i64) { assert x > 0; }",
            &["error[assert]: the assertion might fail"],
            &["mut-overlap", "?"],
        ),
        // The index is also in a variable that nobody wrote.
        (
            "fn swap(x: &mut i64, y: &mut i64) { let t = x; x = y; y = t; }
             fn f(a: &mut [i64], i: u64, j: u64) requires { i < a.len(), j < a.len() } {
                swap(&mut a[i], &mut a[j]); }",
            &[
                "error[mut-overlap]: two `&mut` arguments might be the same element",
                "to prove: i != j\n",
                "known: j < a.len()\n",
                "fault: assert\n",
            ],
            &["?", "index"],
        ),
        // It is all there is if no variable has that value. The overflow is at the index and not at the call.
        (
            "fn two(x: &mut i64, y: &mut i64) { }
             fn g(i: u8) -> u8 { i }
             fn f(mut a: [i64], i: u8, j: u8) { two(&mut a[g(i)], &mut a[g(j
                )]); two(&mut a[i], &mut a[j + 1]); }",
            &["to prove: index(g(i)) != index(g(j ))\n", "a:4:44: error[overflow]"],
            &["?"],
        ),
        // Arrays of structs and enums have their names, as long as all of their columns are the same as in the source.
        (
            "enum E { A, B(i64) }
             fn f(mut a: [P], i: u64) requires { i < a.len() } { a[i].x = 3; prove permutation(a, old(a)); }
             fn g(a: [P], b: [P]) { prove permutation(a, b); } fn h(a: [E], b: [E]) { prove permutation(b, a); }",
            &[
                "to prove: permutation((old(a)[].x{[i] = 3}, a[].on), (old(a)[].x, a[].on))\n",
                "to prove: permutation(a, b)\n",
                "to prove: permutation(b, a)\n",
            ],
            &["?"],
        ),
        // An enum in an array.
        (
            "enum E { A, B(i64) }
             fn f(a: [E], i: u64) requires { i < a.len(), a[i] == E::B(4) } { prove a.len() == 4; prove a[i] == E::A; }",
            &[
                "to prove: a[i] is A\n",
                "to prove: a.len() == 4\n",
                "known: a[i] isn't A\n",
                "known: a[i].B.0 == 4\n",
                "known: a[].B.0.len() == (a[] is A).len()\n",
            ],
            &["?", "] is A.len", "A[i]"],
        ),
        // About an index that the contract doesn't guard.
        (
            "fn f(a: [u8], i: u64) requires { a[i] == 0 } { }",
            &[
                "error[bounds]: an index in this `requires`",
                "to prove: i < a.len()\n",
                "note: if this is about an index",
            ],
            &["?"],
        ),
    ];
    for (src, has, has_not) in programs {
        std::fs::write(dir.join("a"), format!("{types} {src}")).unwrap();
        let (code, text) = troth(&dir, &["prove", "a"]);
        assert_eq!(code, 1, "{text}");
        has.iter().for_each(|part| assert!(text.contains(part), "no {part:?} in {text}"));
        // Not in the source lines that the message quotes.
        let facts = text.lines().filter(|l| l.contains("known: ") || l.contains("to prove: "));
        let facts = facts.collect::<Vec<_>>().join("\n");
        has_not.iter().for_each(|part| assert!(!facts.contains(part), "{part:?} in {text}"));
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// Arguments and final values are in the order of the source.
#[test]
fn run_prints_final_values() {
    let dir = scratch("run");
    let src = "fn f(a: &mut i64, b: i64, c: &mut i64) -> i64 { a = a + b; c = 7; b }
        fn g(a: i64, b: bool) { }";
    std::fs::write(dir.join("a"), src).unwrap();
    let results =
        [&["1", "20", "300"][..], &["1", "20"]].map(|args| troth(&dir, &[&["run", "a", "f"], args].concat()));
    let other = troth(&dir, &["run", "a", "g", "1", "true"]);
    // `ensures` is false, but the interpreter doesn't come to an end, because an index might be outside later.
    std::fs::write(dir.join("a"), "fn f(n: u64) ensures { forall i in 0..n: i < 5 } { }").unwrap();
    let endless = troth(&dir, &["run", "a", "f", "9000000000"]);
    // Outside of an array it is 0, so the second is true, but nothing with such a `requires` verifies.
    std::fs::write(dir.join("a"), "fn f(a: [i64]) requires { a[1] >= 0 } { }").unwrap();
    let [inside, outside] = ["[1,2]", "[1]"].map(|a| troth(&dir, &["run", "a", "f", a]));
    std::fs::write(dir.join("a"), "fn f(n: u64) -> u8 requires { forall i in 0..n: i < 5 } { 1 }").unwrap();
    let requires = troth(&dir, &["run", "a", "f", "9000000000"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert!(requires.0 == 0 && requires.1.contains("couldn't check `requires`"), "{requires:?}");
    assert!(endless.0 == 0 && endless.1.contains("couldn't check `ensures`"), "{endless:?}");
    assert_eq!(inside, (0, "()\n".into()));
    assert!(outside.0 == 0 && outside.1.contains("`requires` has an index out of bounds"), "{outside:?}");
    assert_eq!(results[0], (0, "20\nfinal(a) = 21\nfinal(c) = 7\n".into()));
    assert!(results[1].0 == 2 && results[1].1.contains("`f` takes 3 arguments, not 2"), "{results:?}");
    assert_eq!(other, (0, "()\n".into()));
}

/// The note is there if one side of an `if` in the contract has no index.
#[test]
fn a_note_says_that_it_can_be_an_index() {
    let dir = scratch("note");
    let note = |contract: &str| {
        let src = format!("fn f(a: [u8], i: u64, c: bool) ensures {{ {contract} }} {{ }}");
        std::fs::write(dir.join("a"), src).unwrap();
        let (code, text) = troth(&dir, &["prove", "a"]);
        assert_eq!(code, 1, "{text}");
        text.contains("if this is about an index in the contract")
    };
    let index = note("i > 5 || (if c { a[i] >= 0 } else { true })");
    let none = note("i > 5");
    std::fs::remove_dir_all(dir).unwrap();
    assert!(index && !none);
}

/// Mutants of a function that breaks its contract say nothing about the contract.
#[test]
fn only_proved_functions_are_mutated() {
    let dir = scratch("mutate");
    let two = "fn f(x: i32) -> i32 requires { x < 9 } ensures { result == x + 1 } { x + 2 }
        fn g(x: i32) -> i32 ensures { result == x } { x }
        fn h(x: i32) -> i32 requires { x > 1, x < 1 } ensures { result == x } { x }
        fn set(x: &mut i32) ensures { final(x) >= 0 } { x = 0; }
        fn call(mut x: i32) -> i32 ensures { result >= 0 } { set(&mut x); if x > 9 { x } else { 9 } }
        fn get(a: [u8]) -> u8 requires { a.len() > 0, a[0] > 3 } ensures { result >= 0 } {
        a[0] }
        fn first(a: &mut [i32]) requires { a.len() > 1 } ensures { final(a).len() > 1 } {
        set(&mut a[1]); }
        fn only(a: &mut [u8]) ensures { final(a).len() >= 0 } { prove a.len() >= 0; }";
    std::fs::write(dir.join("a"), two).unwrap();
    let (code, text) = troth(&dir, &["mutate", "a"]);
    std::fs::remove_dir_all(dir).unwrap();
    assert_eq!(code, 0);
    assert!(
        text.contains("f: skipped") && text.contains("g: 1 mutants") && text.contains("h: skipped"),
        "{text}"
    );
    // One less, one more, no assignment, and an empty body.
    assert!(text.contains("set: 4 mutants, 3 killed by a run, 1 still"), "{text}");
    assert!(text.contains("remove this call"), "{text}");
    // The tree also assigns the index of `a[1]` to a variable, which nobody wrote. Without that, it would be 0.
    assert!(text.contains("a:9:20: 1 becomes 0") && !text.contains("remove this assignment"), "{text}");
    // In `only`, although there is nothing but a `prove`, and not in the first function.
    assert!(text.contains("a:10:12: return at once"), "{text}");
    // Not at the `requires`, for which the tree has a `prove`.
    assert!(text.contains("a:7:9: return zeros at once"), "{text}");
}
