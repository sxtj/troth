//! The second engine as a program. With a number, it writes what `orders(seed, 1000)` of the test gives for that seed instead.
//! `edges.py` puts the path of the engine and the text of `orders` in.
#[path = "ENGINE"]
mod engine;
use engine::engine;
use std::io::{Read, Write};

fn main() {
    let mut out = std::io::stdout();
    if let Some(seed) = std::env::args().nth(1) {
        return out.write_all(&orders(seed.parse().unwrap(), 1000)).unwrap();
    }
    let mut input = vec![];
    std::io::stdin().read_to_end(&mut input).unwrap();
    out.write_all(&engine(&input)).unwrap();
}
