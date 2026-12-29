//! What the interpreter says about contracts. Copy it to crates/troth/examples/ and build with
//! `cargo build --release --example interp`. `interp FILE`, with a line `FUNCTION COUNT VALUE..` per run on stdin. Prints the
//! values of `requires` and `ensures`, and 1 if any specification on the way was broken.

use std::io::Read;
use std::sync::Arc;
use troth::interp::{Value, run};

fn value<'a>(w: &mut impl Iterator<Item = &'a str>) -> Value {
    let mut next = || w.next().unwrap();
    match next() {
        "i" => Value::Int(next().parse().unwrap()),
        "b" => Value::Bool(next() == "1"),
        kind => {
            let variant = (kind == "v").then(|| (next().to_string(), next().parse().unwrap()));
            let n: usize = next().parse().unwrap();
            let items = (0..n).map(|_| value(w)).collect();
            match variant {
                Some((name, i)) => Value::Variant(i, name, items),
                None if kind == "a" => Value::Arr(Arc::new(items)),
                None => Value::Tuple(items),
            }
        }
    }
}

fn main() {
    let src = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    let c = troth::compile(&src).ok().unwrap();
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    for line in input.lines() {
        let mut w = line.split(' ');
        let f = w.next().unwrap().parse().unwrap();
        let n: usize = w.next().unwrap().parse().unwrap();
        let args = (0..n).map(|_| value(&mut w)).collect();
        let r = run(&c.program, f, args, 1_000_000, true);
        let show = |x| if let Ok(b) = x { format!("{b}") } else { "err".into() };
        println!("{} {} {}", show(r.requires), r.ensures.map_or("none".into(), show), !r.violations.is_empty() as u8);
    }
}
