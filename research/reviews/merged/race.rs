// race LOOKERS ROUNDS: threads measure memory while others start `sleep 4` through Watched::spawn, as claims.rs does with trothck.
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant};
fn main() {
    let a: Vec<u64> = std::env::args().skip(1).map(|n| n.parse().unwrap()).collect();
    let (stop, looks, late, worst) = (AtomicBool::new(false), AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0));
    std::thread::scope(|s| {
        for _ in 0..a[0] { s.spawn(|| while !stop.load(Relaxed) {
            let t = Instant::now();
            troth::limits::memory(std::process::id());
            let ms = t.elapsed().as_millis() as u64;
            looks.fetch_add(1, Relaxed); worst.fetch_max(ms, Relaxed);
            if ms > 2000 { late.fetch_add(1, Relaxed); }
        }); }
        let mut children = vec![];
        for _ in 0..a[1] {
            let mut c = Command::new("sleep");
            c.arg("4").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
            children.push(troth::limits::Watched::spawn(&mut c).unwrap());
            std::thread::sleep(Duration::from_millis(3));
        }
        for (mut c, w) in children { c.wait().unwrap(); drop(w); }
        stop.store(true, Relaxed);
    });
    println!("{looks:?} looks, {late:?} took more than 2 s, the slowest {worst:?} ms");
}
