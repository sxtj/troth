//! `leave FILE`: how long the printer takes for the core program of a file with and without `unread.rs`. Nothing is proved.
use std::time::Instant;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let c = troth::compile(&std::fs::read_to_string(&a[1]).unwrap()).unwrap_or_else(|d| panic!("{d:?}"));
    let core = troth::checker::Checker::find().unwrap().core(&c.tree).unwrap();
    for v in [false, true] {
        let t = Instant::now();
        let n = troth::native::functions(&core, &[c.tree.len() - 1], v).map(|t| t.len());
        println!("verified {v}: {:?} for {} bytes of core, {n:?}", t.elapsed(), core.len());
    }
}
