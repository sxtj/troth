//! For the review. Usage: copy to `crates/prover/examples/`, `cargo build --release -p troth-prover --example prove_obs`, then `prove_obs FILE STEPS`: reads obligations, one on
//! each line, and prints for each the milliseconds, `proved` or the reason, and the certificate.
use troth_core::Ob;
use troth_core::sexpr::parse;
use troth_prover::{Limits, Outcome, prove};

fn run() {
    let args: Vec<String> = std::env::args().collect();
    let limits = Limits { steps: args[2].parse().unwrap() };
    for line in std::fs::read_to_string(&args[1]).unwrap().lines() {
        let ob = Ob::read(&parse(line).unwrap()[0]).unwrap();
        let start = std::time::Instant::now();
        let out = prove(&ob, &limits);
        let ms = start.elapsed().as_millis();
        match out {
            Outcome::Proved(c) => println!("{ms} proved {c}"),
            Outcome::Failed { reason, .. } => println!("{ms} {reason:?} none"),
        }
    }
}

fn main() {
    std::thread::Builder::new().stack_size(1 << 30).spawn(run).unwrap().join().unwrap();
}
