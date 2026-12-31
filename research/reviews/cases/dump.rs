//! dump DIR FIRST LAST: the random programs of `gen.rs`, with their trees and calls for `trothck run`.
use troth::interp::core_text;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (dir, first, last) = (&args[1], args[2].parse().unwrap(), args[3].parse().unwrap());
    for seed in first..last {
        let (src, calls) = troth::r#gen::generate(seed);
        // A few are too large for the compiler.
        let Ok(c) = troth::compile(&src) else { continue };
        let line = |(name, args): &(String, Vec<_>)| {
            let i = c.program.fns.iter().position(|f| f.name == *name).unwrap();
            let vars = c.program.fns[i].vars.iter().map(|v| &v.ty);
            format!("(run {i} 20000 ({}))\n", core_text(&c.program, args.iter().zip(vars)))
        };
        let write = |end: &str, text: String| std::fs::write(format!("{dir}/{seed}.{end}"), text).unwrap();
        write("troth", src);
        write("tree", troth_core::source::program(&c.tree));
        write("runs", calls.iter().map(line).collect());
    }
}
