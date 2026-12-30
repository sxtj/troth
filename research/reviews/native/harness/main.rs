//! Runs core programs natively. `native-review DIR [BATCH]` reads each DIR/NAME.core, and DIR/NAME.calls with lines
//! `FUNCTION|ARGUMENTS|EXPECTED`. Three things have to hold: the result is the expected one, with a tiny limit on memory it is the
//! same or `resource`, and afterwards the runtime counts exactly the memory of the results.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::time::Duration;
use troth::limits::{self, Limits};
use troth::native;

const LIMITS: Limits = Limits { memory: 3 << 30, time: Duration::from_secs(300) };

const MAIN: &str = r#"
use std::sync::atomic::Ordering::Relaxed;
fn text(r: &Run<Vec<Val>>) -> String {
    let one = |v: &Val| match v {
        Val::Int(n) => format!(" {n}"),
        Val::Arr(ns) => format!(" (arr{})", ns.iter().map(|n| format!(" {n}")).collect::<String>()),
    };
    r.as_ref().map_or_else(|e| e.to_string(), |vs| "done".to_string() + &vs.iter().map(one).collect::<String>())
}
fn main() {
    let run = || for line in std::io::stdin().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split_whitespace().collect();
        let args: Vec<Val> = w[2..].iter().map(|w| match w.strip_prefix("a:") {
            None => Val::Int(w.parse().unwrap()),
            Some(ns) => Val::Arr(ns.split(',').filter(|s| !s.is_empty()).map(|n| n.parse().unwrap()).collect()),
        }).collect();
        let call = |limit: usize| {
            USED.store(0, Relaxed);
            LIMIT.store(limit, Relaxed);
            CALLS[w[0].parse::<usize>().unwrap()](w[1].parse().unwrap(), &args)
        };
        let r = call(1 << 30);
        let used = USED.load(Relaxed);
        let size = |v: &Val| if let Val::Arr(ns) = v { 16 * ns.len() } else { 0 };
        let results: usize = r.iter().flatten().map(size).sum();
        let first = text(&r);
        let mut notes = if used == results { String::new() } else { format!("counted {used} bytes, not {results}. ") };
        let mut stopped = 0;
        for limit in [0, 1, 7, 16, 40, 100, 300, 1000, 3000] {
            match text(&call(limit)) {
                again if again == "resource" => stopped += 1,
                again if again == first => {}
                again => notes += &format!("with {limit} bytes: {again}. "),
            }
        }
        println!("{first}|{stopped}|{notes}");
    };
    on_stack(1 << 30, run).unwrap();
}
"#;

fn build(texts: &[String], exe: &Path) -> Result<String, String> {
    let names: String = (0..texts.len()).map(|i| format!("p{i}::call, ")).collect();
    let main = format!("const CALLS: &[fn(usize, &[Val]) -> Run<Vec<Val>>] = &[{names}];\n{MAIN}");
    let text = native::program(texts, &main);
    let text = text.replace("static USED", "pub static USED").replace("static LIMIT", "pub static LIMIT");
    native::compile(&text, &["-O"], LIMITS, exe)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let dir = Path::new(&args[1]);
    let size = args.get(2).map_or(40, |n| n.parse().unwrap());
    let mut cores: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    cores.retain(|p| p.extension().is_some_and(|e| e == "core"));
    cores.sort();
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut count = |what: &str, n: usize| *counts.entry(what.into()).or_default() += n;
    let exe = dir.join("program");
    for batch in cores.chunks(size) {
        let (mut texts, mut input, mut expected) = (vec![], String::new(), vec![]);
        for path in batch {
            let core = std::fs::read_to_string(path).unwrap();
            let all: Vec<usize> = (0..core.matches("(fn ").count()).collect();
            let text = native::functions(&core, &all, false).unwrap_or_else(|e| panic!("{path:?}: {e}"));
            for line in std::fs::read_to_string(path.with_extension("calls")).unwrap().lines() {
                let [f, args, want] = line.split('|').collect::<Vec<_>>()[..] else { continue };
                input += &format!("{} {f} {args}\n", texts.len());
                expected.push((path, line.to_string(), want.to_string()));
            }
            count("programs", 1);
            count("arrays copied", text.matches(".clone()").count());
            texts.push(text);
        }
        if let Err(e) = build(&texts, &exe) {
            println!("doesn't compile: {}", e.lines().next().unwrap_or_default());
            for (path, text) in batch.iter().zip(&texts) {
                if build(std::slice::from_ref(text), &exe).is_err() {
                    println!("REFUSED {path:?}");
                    count("REFUSED", 1);
                }
            }
            continue;
        }
        let out = limits::run(&mut Command::new(&exe), "the program", &input, LIMITS).unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        let mut lines = text.lines();
        for (path, call, want) in expected {
            let found: Vec<&str> = lines.next().unwrap_or("no answer|0|").split('|').collect();
            count(want.split(' ').next().unwrap(), 1);
            count("stopped by a tiny limit", found[1].parse().unwrap());
            if found[0] != want || !found[2].is_empty() {
                println!("WRONG {path:?} {call}\n  native: {}\n  {}", found[0], found[2]);
                count("WRONG", 1);
            }
        }
    }
    println!("{counts:?}");
    std::process::exit(counts.keys().any(|k| ["WRONG", "REFUSED"].contains(&&k[..])) as i32);
}
