//! Certificates from earlier runs: they fit after an edit, and nothing that is in the cache makes `troth` accept what is wrong, or
//! refuse what is right.

use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use troth::cache::Cache;
use troth::checker::{Checker, Verdict};
use troth::verify::{Report, prove_again};
use troth_prover::Limits;

fn example(name: &str) -> String {
    std::fs::read_to_string(format!("{}/../../examples/{name}.troth", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("troth-cache-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn prove(src: &str, steps: u64, cache: &mut Cache) -> Report {
    let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    prove_again(&c.tree, &Checker::find().unwrap(), &Limits { steps }, cache).unwrap()
}

const STEPS: u64 = 100_000_000;

/// How many obligations have no proof if nothing is searched for.
fn lost(src: &str, cache: &mut Cache) -> usize {
    let report = prove(src, 0, cache);
    let lost = report.obs.iter().filter(|c| c.verdict != Verdict::Ok).count();
    assert_eq!(report.reused + lost, report.obs.len());
    assert_eq!(report.accepted, lost == 0);
    lost
}

#[test]
fn certificates_fit_after_an_edit() {
    let src = example("merge_sort");
    assert!(lost(&src, &mut Cache::default()) > 60, "nearly all of them need the search");
    let mut cache = Cache::default();
    let first = prove(&src, STEPS, &mut cache);
    assert!(first.accepted && first.reused == 0);
    assert_eq!(lost(&src, &mut cache), 0);

    let start = "    let b = a;\n";
    let before = |what: &str| {
        assert_eq!(src.matches(start).count(), 1);
        src.replace(start, &format!("    {what}\n{start}"))
    };
    let small = "fn small() -> u64 ensures { result <= 7 } { 3 }\n";
    let wider = src.replace("fn merge(", "fn merge(extra: u64, ").replace("merge(&mut a", "merge(7, &mut a");
    for (what, edited, new) in [
        ("a comment", format!("// Sorts.\n{src}"), 0),
        ("names", src.replace("mid", "middle").replace("sorted", "in_order"), 0),
        ("a variable", before("let z: u64 = 7;"), 0),
        ("another fact", before("assert 7 < 8;"), 1),
        // What is known about `z` comes before what the rest of the function needs.
        ("a call", small.to_string() + &before("let z = small();"), 1),
        (
            "a loop",
            before("let mut z: u64 = 0; while z < 5 invariant { z <= 5 } decreases 5 - z { z = z + 1; }"),
            5,
        ),
        ("a parameter", wider, 0),
    ] {
        assert!(edited != src, "{what}");
        let lost = lost(&edited, &mut cache);
        assert!(lost <= new, "{what}: {lost} certificates don't fit");
    }
}

/// A program that verifies, and one that doesn't and differs in one place.
fn right_and_wrong() -> (String, String) {
    let right = example("binary_search");
    let wrong = right.replace("else { hi = mid; }", "else { hi = mid - 1; }");
    assert_ne!(right, wrong);
    (right, wrong)
}

#[test]
fn a_damaged_cache_changes_no_verdict() {
    let dir = scratch("damaged");
    let file = dir.join("cache");
    let (right, wrong) = right_and_wrong();
    assert!(prove(&right, STEPS, &mut Cache::open(file.clone()).unwrap()).accepted);
    assert_eq!(lost(&right, &mut Cache::open(file.clone()).unwrap()), 0);
    let text = std::fs::read_to_string(&file).unwrap();
    let (header, body) = text.split_once('\n').unwrap();
    let lines: Vec<&str> = body.lines().collect();
    // What the lines have in front of the certificate.
    let heads = || lines.iter().map(|l| l.rsplit_once(';').unwrap().0);
    let with = |cert: &str| heads().map(|head| format!("{head};{cert}\n")).collect::<String>();
    let huge = u32::MAX;

    let mut seed = 1u64;
    let mut random = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    let mut damaged: Vec<Vec<u8>> = (0..40)
        .map(|round| {
            let mut bytes = body.as_bytes().to_vec();
            for _ in 0..1 + round * 5 {
                let i = random(bytes.len() - 1);
                match random(4) {
                    0 => bytes.truncate(i.max(200)),
                    1 => _ = bytes.remove(i),
                    2 => bytes[i] = b"0123456789() ;\n-\xff"[random(17)],
                    _ => bytes.insert(i, b'9'),
                }
            }
            bytes
        })
        .collect();
    // The certificates of other obligations.
    let others = lines.iter().cycle().skip(7).map(|l| l.rsplit_once(';').unwrap().1);
    damaged
        .push(heads().zip(others).map(|(head, cert)| format!("{head};{cert}\n")).collect::<String>().into());
    for cert in [
        "",
        "(lin)",
        "(lin (0 -1))",
        "(contra 0 0)",
        &format!("(lin ({huge} 1))"),
        &format!("(contra {huge} {huge})"),
        &format!("(lem (aeqrefl (var {huge})) (lin (0 1)))"),
        &format!("(skolem 0 (skolem {huge} (lin (0 1))))"),
        &format!("(lin (0 {}))", i128::MAX),
        &"(".repeat(1_000_000),
        &format!("{}(lin){}", "(expand 0 ".repeat(1_000_000), ")".repeat(1_000_000)),
        &format!("(split (le {}0{} 1) (lin) (lin))", "(len ".repeat(100_000), ")".repeat(100_000)),
    ] {
        // A million brackets for each line would be a slow test.
        let lines = if cert.len() > 1000 {
            with(cert).lines().take(3).collect::<Vec<_>>().join("\n")
        } else {
            with(cert)
        };
        damaged.push(lines.into());
    }
    // Every variable and position is as large as it can be, and so is the first new variable.
    damaged.push(body.replace(['1', '2', '3'], &huge.to_string()).into());
    let fresh = |line: &&str| {
        let [goal, _, rest] = line.splitn(3, ';').collect::<Vec<_>>()[..] else { panic!("{line}") };
        format!("{goal};{huge};{rest}\n")
    };
    damaged.push(lines.iter().map(fresh).collect::<String>().into());
    damaged.push(vec![b';'; 100_000]);

    for (i, body) in damaged.iter().enumerate() {
        for (src, accepted) in [(&wrong, false), (&right, true)] {
            std::fs::write(&file, [header.as_bytes(), b"\n", body].concat()).unwrap();
            let report = prove(src, STEPS, &mut Cache::open(file.clone()).unwrap());
            assert_eq!(report.accepted, accepted, "damage {i}");
        }
        // The last run has found again what was lost.
        assert_eq!(lost(&right, &mut Cache::open(file.clone()).unwrap()), 0, "damage {i}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// `troth prove` with the cache in `dir`, and a script in place of the checker if there is one.
fn troth(dir: &Path, program: &Path, script: Option<&str>) -> Command {
    let mut troth = Command::new(env!("CARGO_BIN_EXE_troth"));
    troth.arg("prove").arg(program).env("TROTH_CACHE", dir.join("cache"));
    if let Some(script) = script {
        // Another process writes it, as in `checker.rs`.
        let fake = dir.join("trothck");
        let write = r#"printf %s "$1" > "$0" && chmod 755 "$0""#;
        let text = format!("#!/bin/sh\n{script}\n");
        assert!(Command::new("sh").args(["-c", write]).arg(&fake).arg(text).status().unwrap().success());
        troth.env("TROTHCK", fake).env("REAL", Checker::find().unwrap().path).env("MARK", dir.join("mark"));
    }
    troth
}

fn code(out: &Output) -> i32 {
    out.status.code().unwrap_or_else(|| panic!("{out:?}"))
}

/// The checker of the prover takes a certificate that `trothck` refuses, or that it can't cope with. That would be a bug, which must not
/// stay in the cache.
#[test]
fn what_trothck_refuses_is_searched_for_again() {
    let (right, wrong) = right_and_wrong();
    for (name, first) in
        [("rejects", r#""$REAL" "$@" | sed 's/ ok)/ rejected)/'; exit 1"#), ("killed", "kill -9 $$")]
    {
        let dir = scratch(name);
        let program = dir.join("program.troth");
        std::fs::write(&program, &right).unwrap();
        let script = format!(
            r#"if [ "$1" = check ] && [ ! -e "$MARK" ]; then touch "$MARK"; {first}; fi; exec "$REAL" "$@""#
        );
        let run = || code(&troth(&dir, &program, Some(&script)).output().unwrap());
        // Without certificates from before, there is no second try.
        assert_ne!(run(), 0, "{name}");
        assert_eq!(run(), 0, "{name}");
        std::fs::remove_file(dir.join("mark")).unwrap();
        assert_eq!(run(), 0, "{name}");
        std::fs::remove_file(dir.join("mark")).unwrap();
        std::fs::write(&program, &wrong).unwrap();
        assert_eq!(code(&troth(&dir, &program, Some(&script)).output().unwrap()), 1, "{name}");
        std::fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn files_of_others_stay() {
    let dir = scratch("files");
    let (program, cache) = (dir.join("program.troth"), dir.join("cache"));
    std::fs::write(&program, example("binary_search")).unwrap();
    let run = || troth(&dir, &program, None).output().unwrap();
    let stderr = |out: &Output| String::from_utf8(out.stderr.clone()).unwrap();

    std::fs::write(&cache, "my notes\n").unwrap();
    let out = run();
    assert_eq!(code(&out), 2);
    assert!(stderr(&out).contains("isn't a cache of troth"), "{out:?}");
    assert_eq!(std::fs::read_to_string(&cache).unwrap(), "my notes\n");
    // An empty one may be there already, and no name means no cache.
    std::fs::write(&cache, "").unwrap();
    assert_eq!(code(&run()), 0);
    assert!(std::fs::read_to_string(&cache).unwrap().starts_with("troth cache 1\n"));
    let out = troth(&dir, &program, None).env("TROTH_CACHE", "").output().unwrap();
    assert_eq!((code(&out), stderr(&out)), (0, String::new()));

    // One that can't be written doesn't matter for the proof.
    std::fs::remove_file(&cache).unwrap();
    let mode = |mode| std::fs::set_permissions(&dir, std::fs::Permissions::from_mode(mode)).unwrap();
    mode(0o555);
    let out = run();
    mode(0o755);
    assert_eq!(code(&out), 0);
    // `root` can write everywhere.
    assert!(cache.exists() || stderr(&out).starts_with("note: can't write the cache"), "{out:?}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn several_at_once() {
    let dir = scratch("several");
    let programs = ["binary_search", "sort", "bounded", "ledger"].map(|name| {
        let program = dir.join(format!("{name}.troth"));
        std::fs::write(&program, example(name)).unwrap();
        program
    });
    for _ in 0..3 {
        let start =
            |p: &PathBuf| troth(&dir, p, None).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        for child in programs.iter().chain(&programs).map(start).collect::<Vec<_>>() {
            let out = child.wait_with_output().unwrap();
            assert_eq!((code(&out), out.stderr.len()), (0, 0), "{out:?}");
        }
    }
    // Who came last has lost nothing of its own, and no other files are left.
    let mut cache = Cache::open(dir.join("cache")).unwrap();
    assert!(programs.iter().any(|p| lost(&std::fs::read_to_string(p).unwrap(), &mut cache) == 0));
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), programs.len() + 1);
    std::fs::remove_dir_all(dir).unwrap();
}
