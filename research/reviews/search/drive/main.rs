//! `drive OBLIGATIONS CERTS [STEPS]`: runs the search on each line, writes certificates for `trothck refute`, and prints for each line what came out:
//! `N ok|saturated|timeout|overflow|PANIC MILLISECONDS STEPS GOALS FOUND REJECTED OVERFLOW HASH`.
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use troth_core::{Ob, sexpr};
use troth_prover::{Limits, Outcome, prove};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let text = std::fs::read_to_string(&args[1]).unwrap();
    let steps = args.get(3).map_or(100_000_000, |s| s.parse().unwrap());
    let lines: Vec<&str> = text.lines().filter(|l| !l.trim().is_empty()).collect();
    let next = AtomicUsize::new(0);
    let out = Mutex::new(vec![(String::new(), String::new()); lines.len()]);
    let work = || loop {
        let i = next.fetch_add(1, Ordering::Relaxed);
        let Some(line) = lines.get(i) else { return };
        let ob = match sexpr::parse(line).and_then(|s| Ob::read(&s[0])) {
            Ok(ob) => ob,
            Err(e) => { out.lock().unwrap()[i] = (format!("{i} unread {e}"), "none".into()); continue }
        };
        let t = std::time::Instant::now();
        #[cfg(feature = "stats")]
        { troth_prover::stats::STEPS.with(|n| n.set(0)); troth_prover::stats::GOALS.with(|n| n.set([0; 4])); }
        let r = std::panic::catch_unwind(|| prove(&ob, &Limits { steps }));
        let ms = t.elapsed().as_millis();
        #[cfg(feature = "stats")]
        let stats = format!("{} {}", troth_prover::stats::STEPS.with(|n| n.get()), troth_prover::stats::GOALS.with(|n| n.get()).map(|n| n.to_string()).join(" "));
        #[cfg(not(feature = "stats"))]
        let stats = "0 0 0 0 0";
        let (name, cert) = match &r {
            Err(_) => ("PANIC".to_string(), "none".to_string()),
            Ok(Outcome::Proved(c)) => ("ok".into(), c.to_string()),
            Ok(Outcome::Failed { reason, .. }) => (format!("{reason:?}").to_lowercase(), "none".into()),
        };
        // FNV of everything that came out, so that two runs can be compared.
        let hash = r.as_ref().map(|r| format!("{r:?}")).unwrap_or_default().bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        out.lock().unwrap()[i] = (format!("{i} {name} {ms} {stats} {hash:x} {}", ob.kind), cert);
    };
    let threads = std::env::var("THREADS").map_or(6, |n| n.parse().unwrap());
    std::thread::scope(|s| {
        for _ in 0..threads { std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(s, work).unwrap(); }
    });
    let out = out.into_inner().unwrap();
    std::fs::write(&args[2], format!("(certs\n{}\n)\n", out.iter().map(|o| o.1.as_str()).collect::<Vec<_>>().join("\n"))).unwrap();
    out.iter().for_each(|o| println!("{}", o.0));
}
