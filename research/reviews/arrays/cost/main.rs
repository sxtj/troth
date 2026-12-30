//! `native-cost DIR EXE` runs DIR/NAME.core with DIR/NAME.calls as `../../native/harness` does, and prints a line for each call: its result, how many
//! bytes were counted in all, and how many at most at once. `cost.py` builds this with two versions of the compiler and compares them.

use std::path::Path;
use std::process::Command;
use std::time::Duration;
use troth::limits::{self, Limits};
use troth::native;

const LIMITS: Limits = Limits { memory: 3 << 30, time: Duration::from_secs(300) };

const MAIN: &str = r#"
use std::sync::atomic::Ordering::Relaxed;
fn main() {
    let run = || for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split_whitespace().collect();
        let args: Vec<Val> = w[3..].iter().map(|w| match w.strip_prefix("a:") {
            None => Val::Int(w.parse().unwrap()),
            Some(ns) => Val::Arr(ns.split(',').filter(|s| !s.is_empty()).map(|n| n.parse().unwrap()).collect()),
        }).collect();
        [&USED, &TOTAL, &PEAK].map(|n| n.store(0, Relaxed));
        let r = CALLS[w[1].parse::<usize>().unwrap()](w[2].parse().unwrap(), &args);
        println!("{} {} {}|{}|{r:?}", w[0], w[2], TOTAL.load(Relaxed), PEAK.load(Relaxed));
    };
    on_stack(1 << 30, run).unwrap();
}
"#;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let mut cores: Vec<_> = std::fs::read_dir(&args[1]).unwrap().map(|e| e.unwrap().path()).collect();
    cores.retain(|p| p.extension().is_some_and(|e| e == "core"));
    cores.sort();
    for batch in cores.chunks(40) {
        let (mut texts, mut input) = (vec![], String::new());
        for path in batch {
            let core = std::fs::read_to_string(path).unwrap();
            let all: Vec<usize> = (0..core.matches("(fn ").count()).collect();
            for line in std::fs::read_to_string(path.with_extension("calls")).unwrap().lines() {
                let [f, args, _] = line.split('|').collect::<Vec<_>>()[..] else { continue };
                input += &format!("{} {} {f} {args}\n", path.file_stem().unwrap().display(), texts.len());
            }
            texts.push(native::functions(&core, &all, false).unwrap_or_else(|e| panic!("{path:?}: {e}")));
        }
        let names: String = (0..texts.len()).map(|i| format!("p{i}::call, ")).collect();
        let text = native::program(
            &texts,
            &format!("const CALLS: &[fn(usize, &[Val]) -> Run<Vec<Val>>] = &[{names}];\n{MAIN}"),
        );
        // `reserve` is the only place that counts more.
        let (declared, counted) = ("static USED", "    USED.store(used, Relaxed);\n    Ok(())");
        assert_eq!([text.matches(declared).count(), text.matches(counted).count()], [1, 1]);
        let statics = "static TOTAL: AtomicUsize = AtomicUsize::new(0);\npub static PEAK: AtomicUsize = AtomicUsize::new(0);";
        let text = text.replace(declared, &format!("pub {statics}\npub {declared}")).replace(
            counted,
            &format!("    TOTAL.fetch_add(bytes.unwrap(), Relaxed);\n    PEAK.fetch_max(used, Relaxed);\n{counted}"),
        );
        native::compile(&text, &["-O"], LIMITS, Path::new(&args[2])).unwrap();
        let out = limits::run(&mut Command::new(&args[2]), "the program", &input, LIMITS).unwrap();
        print!("{}", String::from_utf8(out.stdout).unwrap());
    }
}
