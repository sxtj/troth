//! Times each step of `troth prove`. Run with
//! `cargo run --release -p troth --example bench -- examples/*.troth`. BENCHMARKS.md has results.

use std::time::Instant;
use troth::checker::{Checker, certs_text};
use troth_core::source;
use troth_prover::{Outcome, prove};

const ROUNDS: usize = 20;

fn main() {
    let checker = Checker::find().expect("trothck");
    println!("Median of {ROUNDS} rounds in ms (maximum in parentheses). The search uses one thread.\n");
    println!("| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |");
    println!("|---|---|---|---|---|---|---|---|");
    for file in std::env::args().skip(1) {
        let src = std::fs::read_to_string(&file).expect("a readable file");
        let name = file.rsplit('/').next().unwrap().trim_end_matches(".troth");
        row(name, &src, &checker);
    }
    // The code after an `if` is walked once per branch.
    for n in [2, 4, 6, 8, 10] {
        let ifs = "    if x > y { x = x - 1; } else { x = x + 1; }\n".repeat(n);
        let src = format!(
            "fn f(mut x: i64, y: i64) -> i64\n    requires {{ -1000 <= x, x <= 1000 }}\n{{\n{ifs}    x\n}}\n"
        );
        row(&format!("{n} `if`s in a row"), &src, &checker);
    }
}

fn row(name: &str, src: &str, checker: &Checker) {
    let mut times = [const { vec![] }; 4];
    let (mut obligations, mut bytes) = (0, 0);
    for _ in 0..ROUNDS {
        let mut last = Instant::now();
        let mut step = 0;
        let mut lap = || {
            times[step].push(last.elapsed().as_secs_f64() * 1000.0);
            step += 1;
            last = Instant::now();
        };
        let tree = troth::compile(src).unwrap_or_else(|d| panic!("{name}: {d:?}")).tree;
        std::hint::black_box(source::program(&tree));
        lap();
        let obs = checker.obligations(&tree).unwrap();
        lap();
        let certs: Vec<_> = obs
            .iter()
            .map(|ob| match prove(ob, &Default::default()) {
                Outcome::Proved(cert) => Some(cert),
                Outcome::Failed { reason, .. } => panic!("{name}: {} {reason:?}", ob.kind),
            })
            .collect();
        lap();
        assert!(checker.check(&tree, &certs).unwrap().1);
        lap();
        (obligations, bytes) = (obs.len(), certs_text(&certs).len());
    }
    let cells = times.map(|mut t| {
        t.sort_by(f64::total_cmp);
        format!("{:.1} ({:.1})", t[t.len() / 2], t[t.len() - 1])
    });
    println!("| {name} | {} | {obligations} | {} | {bytes} |", src.lines().count(), cells.join(" | "));
}
