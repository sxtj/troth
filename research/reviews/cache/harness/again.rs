//! Proves programs with an empty cache, and then again with no steps for the search, so that only the cache can prove anything.
//! Prints how many certificates weren't found again, and how long both took.
//!
//!     again [--steps N] [--show] FILE[+FILE..]..     each argument is a program
//!     again [--steps N] [--show] --gen FROM TO       programs of `gen.rs`
//!
//! With `--insert TEXT`, the second time is for the program with this at the start of every function whose `{` has a line of its own.

use std::time::Instant;
use troth::cache::Cache;
use troth::checker::{Checker, Verdict};
use troth::diag::Sources;
use troth::verify::{Report, prove_again};
use troth_prover::Limits;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (mut steps, mut show, mut programs, mut insert) = (100_000_000, false, vec![], String::new());
    let mut args = args.into_iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--steps" => steps = args.next().unwrap().parse().unwrap(),
            "--show" => show = true,
            "--insert" => insert = args.next().unwrap(),
            "--gen" => {
                let [from, to] = [0, 1].map(|_| args.next().unwrap().parse::<u64>().unwrap());
                programs.extend((from..to).map(|s| (format!("seed {s}"), vec![(String::new(), troth::r#gen::generate(s).0)])));
            }
            files => programs.push((
                files.to_string(),
                files.split('+').map(|f| (f.to_string(), std::fs::read_to_string(f).unwrap())).collect(),
            )),
        }
    }
    let checker = Checker::find().unwrap();
    let (mut all, mut missed, mut bad) = (0, 0, 0);
    let many = programs.len() > 50;
    for (name, files) in programs {
        let edited = files.iter().map(|(f, text)| (f.clone(), text.replace("\n{\n", &format!("\n{{\n{insert}\n")))).collect();
        let Ok(c) = troth::compile_files(&Sources::new(files)) else { continue };
        let edited = match troth::compile_files(&Sources::new(edited)) {
            Ok(c) => c,
            Err(d) => panic!("{d:?}"),
        };
        let mut cache = Cache::default();
        let mut run = |tree, steps| -> (Report, f64) {
            let start = Instant::now();
            let report = prove_again(tree, &checker, &Limits { steps }, &mut cache).unwrap();
            (report, start.elapsed().as_secs_f64())
        };
        let (first, t1) = run(&c.tree, steps);
        let (again, t2) = run(&edited.tree, 0);
        let ok = |r: &Report| r.obs.iter().filter(|o| o.verdict == Verdict::Ok).count();
        if !insert.is_empty() {
            println!("{name}: {} of {} proved with what the first run found, {t1:.2} s, then {t2:.2} s", ok(&again), again.obs.len());
            continue;
        }
        let lost: Vec<_> =
            first.obs.iter().zip(&again.obs).filter(|(a, b)| a.verdict == Verdict::Ok && b.verdict != Verdict::Ok).collect();
        all += ok(&first);
        missed += lost.len();
        bad += !lost.is_empty() as usize;
        if !many || !lost.is_empty() {
            println!(
                "{name}: {} obligations, {} proved, {} reused at once, {} NOT found again, {t1:.2} s, then {t2:.2} s",
                first.obs.len(),
                ok(&first),
                first.reused,
                lost.len()
            );
        }
        if show {
            for (i, (a, b)) in first.obs.iter().zip(&again.obs).enumerate() {
                if a.verdict == Verdict::Ok && b.verdict != Verdict::Ok {
                    println!("  #{i} {} in function {}: {}", a.id, a.ob.func, first.certs[i].as_ref().unwrap());
                }
            }
        }
    }
    println!("total: {all} certificates, {missed} not found again, in {bad} programs");
}
