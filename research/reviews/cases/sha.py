#!/usr/bin/env python3
"""The incremental SHA-256 of `sha256.rs` against `hashlib`: every length up to 300, split in two at every place, and random parts.

    python3 tools/limit.py --seconds 60 4 python3 research/reviews/cases/sha.py
"""
import hashlib, os, subprocess, sys, tempfile

source = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../crates/troth/src/sha256.rs"))
RUST = """#[path = "SOURCE"]
mod sha256;
use sha256::{Sha256, hex};
fn main() {
    let data: Vec<u8> = (0..70000u32).map(|i| (i.wrapping_mul(2654435761) >> 13) as u8).collect();
    let mut seed = 1u32;
    let mut random = |n: usize| { seed = seed.wrapping_mul(1103515245).wrapping_add(12345); (seed >> 8) as usize % n };
    let mut compared = 0;
    for n in 0..=300 {
        let all = hex(&data[..n]);
        println!("{n} {all}");
        for i in 0..=n {
            let mut parts = Sha256::default();
            parts.add(&data[..i]);
            // A copy that goes on differently must not change the first one.
            let mut copy = parts.clone();
            copy.add(b"something else");
            parts.add(&data[i..n]);
            assert_eq!(parts.hex(), all, "{n} split at {i}");
            compared += 1;
        }
    }
    for _ in 0..3000 {
        let n = random(70000);
        let (mut parts, mut at) = (Sha256::default(), 0);
        let most = [3, 64, 65, 200, 5000][random(5)];
        while at < n { let k = random(most + 1).min(n - at); parts.add(&data[at..at + k]); at += k; }
        println!("{n} {}", parts.hex());
        compared += 1;
    }
    eprintln!("{compared} splits");
}
"""
dir = tempfile.mkdtemp(prefix="sha")
open(dir + "/main.rs", "w").write(RUST.replace("SOURCE", source))
subprocess.run(["rustc", "--edition", "2024", "-O", "-A", "warnings", "-o", dir + "/main", dir + "/main.rs"], check=True)
data = bytes((i * 2654435761 % 2**32 >> 13) & 255 for i in range(70000))
lines = subprocess.run([dir + "/main"], check=True, capture_output=True, text=True).stdout.splitlines()
wrong = [l for l in lines if hashlib.sha256(data[:int(l.split()[0])]).hexdigest() != l.split()[1]]
print(len(lines), "hashes compared with hashlib,", len(wrong), "wrong", wrong[:2])
sys.exit(bool(wrong))
