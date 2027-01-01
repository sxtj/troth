//! Certificates from earlier runs: they fit after an edit, and nothing that is in the cache makes `troth` accept what is wrong, or
//! refuse what is right.

use std::os::unix::fs::{MetadataExt, PermissionsExt};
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

/// The place of each fact is kept too, because others can look the same and not be what is needed.
#[test]
fn nothing_is_lost_without_an_edit() {
    let chain = |conditions: &str, claim: &str| {
        let n = conditions.split(", ").count();
        let ifs: String = conditions.split(", ").map(|c| format!("if {c} {{ ")).collect();
        let params = "a: i64, b: i64, c: i64, d: i64, e: i64, f: i64";
        format!(
            "fn chain({params}) -> bool {{ {ifs} assert {claim}; return true; {} false }}",
            "} ".repeat(n)
        )
    };
    for src in [
        chain("a <= e, a <= b, b <= c, c <= d, f <= d", "a <= d"),
        chain("a > 5, b > 5, c < 3, b < 3", "false"),
        // Needs something about a variable that no needed fact has.
        example("ring_buffer"),
    ] {
        let mut cache = Cache::default();
        assert!(prove(&src, STEPS, &mut cache).accepted, "{src}");
        assert_eq!(lost(&src, &mut cache), 0, "{src}");
    }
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

    // Next to wrong ones with the same goal, the right ones are still found. So are deep ones.
    let lemmas = |line: &str| {
        let (head, cert) = line.rsplit_once(';').unwrap();
        // One that adds facts would give its own ones other positions.
        let simple = cert.starts_with("(lin") || cert.starts_with("(contra");
        let (new, deep) = (head.split(';').nth(1).unwrap(), if simple { 1500 } else { 0 });
        format!("{head};{}{cert}{}\n", format!("(lem (aeqrefl (var {new})) ").repeat(deep), ")".repeat(deep))
    };
    let deep = lines.iter().map(|l| lemmas(l)).collect::<String>();
    assert!(deep.contains("(lem (aeqrefl"));
    for body in [with("(lin)") + body, deep] {
        std::fs::write(&file, format!("{header}\n{body}")).unwrap();
        assert_eq!(lost(&right, &mut Cache::open(file.clone()).unwrap()), 0);
    }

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
        // Without certificates from before, there is no second try. And nothing that `trothck` didn't accept is kept.
        assert_ne!(run(), 0, "{name}");
        assert!(!dir.join("cache").exists(), "{name}");
        assert_eq!(run(), 0, "{name}");
        std::fs::remove_file(dir.join("mark")).unwrap();
        assert_eq!(run(), 0, "{name}");
        std::fs::remove_file(dir.join("mark")).unwrap();
        std::fs::write(&program, &wrong).unwrap();
        assert_eq!(code(&troth(&dir, &program, Some(&script)).output().unwrap()), 1, "{name}");
        // The certificates of another program aren't to blame, except for two that this one has used as well.
        let other = example("sort");
        assert!(prove(&other, STEPS, &mut Cache::open(dir.join("cache")).unwrap()).accepted);
        // One that refuses each time is asked once with certificates from before, and once without. The fifth time, it would give in.
        let mark = dir.join("mark");
        std::fs::write(&program, &right).unwrap();
        std::fs::write(&mark, "").unwrap();
        let script = format!(
            r#"if [ "$1" = check ] && [ $(wc -l < "$MARK") -lt 4 ]; then echo >> "$MARK"; {first}; fi; exec "$REAL" "$@""#
        );
        assert_ne!(code(&troth(&dir, &program, Some(&script)).output().unwrap()), 0, "{name}");
        let asked = std::fs::read_to_string(&mark).unwrap().lines().count();
        // A refusal is followed by a question about the part that was proved.
        assert!(asked < 4, "{name}: {asked}");
        let mut cache = Cache::open(dir.join("cache")).unwrap();
        let (others, own) = (lost(&other, &mut cache), lost(&right, &mut cache));
        // Without an answer, nobody knows which ones are bad.
        assert!(others <= 2 && (own > 0) == (name == "rejects"), "{name}: {others}, {own}");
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

    let evidence = dir.join("evidence");
    assert_eq!(code(&troth(&dir, &program, None).arg("--evidence").arg(&evidence).output().unwrap()), 0);
    let files = || std::fs::read_dir(&evidence).unwrap().count();
    let before = files();
    std::fs::write(&cache, "my notes\n").unwrap();
    let out = troth(&dir, &program, None).arg("--evidence").arg(&evidence).output().unwrap();
    assert_eq!((code(&out), files()), (2, before));
    assert!(stderr(&out).contains("isn't a cache of troth"), "{out:?}");
    assert_eq!(std::fs::read_to_string(&cache).unwrap(), "my notes\n");
    // Also if they are written while the proof runs.
    std::fs::remove_file(&cache).unwrap();
    let notes = r#"[ "$1" = check ] && echo "my notes" > "$TROTH_CACHE"; exec "$REAL" "$@""#;
    let out = troth(&dir, &program, Some(notes)).output().unwrap();
    assert_eq!(code(&out), 0);
    assert!(stderr(&out).contains("isn't a cache of troth"), "{out:?}");
    assert_eq!(std::fs::read_to_string(&cache).unwrap(), "my notes\n");
    for other in ["/dev/null", dir.to_str().unwrap()] {
        let out = troth(&dir, &program, None).env("TROTH_CACHE", other).output().unwrap();
        assert!(code(&out) == 2 && stderr(&out).contains("isn't a file"), "{out:?}");
    }
    // An empty one may be there already, and no name means no cache.
    std::fs::write(&cache, "").unwrap();
    assert_eq!(code(&run()), 0);
    assert!(std::fs::read_to_string(&cache).unwrap().starts_with("troth cache 1\n"));
    let out = troth(&dir, &program, None).env("TROTH_CACHE", "").output().unwrap();
    assert_eq!((code(&out), stderr(&out)), (0, String::new()));

    // It is replaced in one step, by one with the same rights, and only if there is something new.
    let mode = |file, mode| std::fs::set_permissions(file, std::fs::Permissions::from_mode(mode)).unwrap();
    let inode = || std::fs::metadata(&cache).unwrap().ino();
    mode(&cache, 0o600);
    let (old, number) = (dir.join("old"), inode());
    std::fs::hard_link(&cache, &old).unwrap();
    let text = std::fs::read_to_string(&old).unwrap();
    assert_eq!((code(&run()), inode()), (0, number));
    std::fs::write(&program, example("sort")).unwrap();
    let link = dir.join("link");
    std::os::unix::fs::symlink(&cache, &link).unwrap();
    assert_eq!(code(&troth(&dir, &program, None).env("TROTH_CACHE", &link).output().unwrap()), 0);
    assert!(inode() != number && link.is_symlink());
    assert_eq!(std::fs::read_to_string(&old).unwrap(), text);
    assert_eq!(std::fs::metadata(&cache).unwrap().permissions().mode() & 0o777, 0o600);
    let (early, later) = (dir.join("early"), dir.join("later"));
    std::os::unix::fs::symlink("later", &early).unwrap();
    assert_eq!(code(&troth(&dir, &program, None).env("TROTH_CACHE", &early).output().unwrap()), 0);
    assert!(early.is_symlink() && later.is_file());
    // `root` can write one that is read-only.
    let old_text = std::fs::read(&later).unwrap();
    mode(&later, 0o444);
    let is_root = std::fs::File::options().write(true).open(&later).is_ok();
    std::fs::write(&program, example("bounded")).unwrap();
    let out = troth(&dir, &program, None).env("TROTH_CACHE", &early).output().unwrap();
    assert_eq!(code(&out), 0);
    assert_eq!(std::fs::read(&later).unwrap() == old_text, !is_root);
    assert_eq!(stderr(&out).contains("can't write the cache"), !is_root);

    // If the disk is full in the middle, the old one stays, and nothing else. Files can have up to 0.5 or 1 MB here.
    let big = text + &format!("1;0;(lin{})\n", " ".repeat(2 << 20));
    std::fs::write(&cache, &big).unwrap();
    let names = || std::fs::read_dir(&dir).unwrap().count();
    let before = names();
    let limited = troth(&dir, &program, None);
    let mut sh = Command::new("sh");
    sh.args(["-c", r#"trap '' XFSZ; ulimit -f 1000; exec "$0" "$@""#]).arg(limited.get_program());
    let out = sh.args(limited.get_args()).env("TROTH_CACHE", &cache).output().unwrap();
    assert!(code(&out) == 0 && stderr(&out).contains("can't write the cache"), "{out:?}");
    assert_eq!((std::fs::read_to_string(&cache).unwrap() == big, names()), (true, before));

    // One that can't be read is an error, unless `root` asks.
    mode(&cache, 0o000);
    let out = run();
    assert!(code(&out) == 2 || std::fs::read(&cache).is_ok(), "{out:?}");

    // One that can't be written doesn't matter for the proof.
    std::fs::remove_file(&cache).unwrap();
    mode(&dir, 0o555);
    let out = run();
    mode(&dir, 0o755);
    assert_eq!(code(&out), 0);
    // `root` can write everywhere.
    assert!(cache.exists() || stderr(&out).starts_with("note: can't write the cache"), "{out:?}");
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn others_keep_their_certificates() {
    let dir = scratch("others");
    let file = dir.join("cache");
    let open = || Cache::open(file.clone()).unwrap();
    // Both begin before one of them ends.
    let (sort, search) = (example("sort"), example("binary_search"));
    let mut caches = [open(), open()];
    for (src, cache) in [&sort, &search].into_iter().zip(&mut caches) {
        assert!(prove(src, STEPS, cache).accepted);
    }
    assert_eq!((lost(&sort, &mut open()), lost(&search, &mut open())), (0, 0));

    // If there is too much, the oldest goes.
    let mut text = std::fs::read_to_string(&file).unwrap();
    for i in 0..70 {
        text += &format!("{i};0;(lin{})\n", " ".repeat(1 << 20));
    }
    std::fs::write(&file, text).unwrap();
    let new = example("bounded");
    assert!(prove(&new, STEPS, &mut open()).accepted);
    assert!((60 << 20..=64 << 20).contains(&std::fs::metadata(&file).unwrap().len()));
    assert_eq!((lost(&new, &mut open()), lost(&sort, &mut open())), (0, 0));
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
