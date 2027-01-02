//! `prove`, invariants and contracts of proved functions, against the interpreter, on random programs. `source_claims`
//! starts at the source tree, so it can't see a `prove` that the front end lost, and `differential.rs` compares only
//! results and contracts.

use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use troth::cache::Cache;
use troth::checker::Checker;
use troth::interp::{Outcome, run};
use troth::verify::{Status, prove_again};

#[test]
fn claims_of_proved_functions_hold() {
    let checker = Checker::find().unwrap();
    // Less work than for real programs, since most claims here are false.
    let limits = troth_prover::Limits { steps: 5_000 };
    let programs: u64 = std::env::var("PROGRAMS").map_or(200, |n| n.parse().unwrap());
    let (next, proved, noticed) = (AtomicU64::new(0), AtomicUsize::new(0), AtomicUsize::new(0));
    let reused = AtomicUsize::new(0);
    let work = || {
        // Certificates of the other programs are at hand too.
        let mut cache = Cache::default();
        loop {
            let seed = next.fetch_add(1, Relaxed);
            if seed >= programs {
                return;
            }
            let (src, calls) = troth::r#gen::generate(seed);
            let c = match troth::compile(&src) {
                // As in `differential.rs`, a few programs are too much for the compiler.
                Err(d) if ["spec-too-large", "type-too-large", "list-too-long"].contains(&d[0].code) => {
                    continue;
                }
                c => c.unwrap_or_else(|e| panic!("seed {seed}: {e:?}\n{src}")),
            };
            let report = prove_again(&c.tree, &checker, &limits, &mut cache)
                .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            reused.fetch_add(report.reused, Relaxed);
            for (name, args) in calls {
                let f = c.program.fns.iter().position(|f| f.name == name).unwrap();
                let r = run(&c.program, f, args.clone(), 20_000, true);
                if r.requires != Ok(true) {
                    continue;
                }
                let faulted = matches!(r.outcome, Outcome::Fault(..));
                let wrong = faulted || r.ensures == Some(Ok(false)) || !r.violations.is_empty();
                if report.status[f] == Status::Proved {
                    assert!(
                        !wrong,
                        "seed {seed}, {name}({args:?}): {:?} at {:?}\n{src}",
                        r.outcome, r.violations
                    );
                    proved.fetch_add(1, Relaxed);
                } else {
                    noticed.fetch_add(!r.violations.is_empty() as usize, Relaxed);
                }
            }
        }
    };
    std::thread::scope(|s| {
        (0..std::thread::available_parallelism().map_or(4, |n| n.get())).for_each(|_| _ = s.spawn(work));
    });
    // Otherwise the generator has stopped testing anything.
    let (proved, noticed) = (proved.into_inner(), noticed.into_inner());
    println!("{proved} runs of proved functions, {noticed} runs of others with a false claim");
    assert!(proved as u64 > programs / 20 && noticed as u64 > programs / 20 && reused.into_inner() > 0);
}
