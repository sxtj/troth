//! The programs in `examples/`, `tests/run/` and `tests/negative/`.

use std::path::{Path, PathBuf};
use troth::checker::{self, Checker};
use troth::interp::{Outcome, core_text, parse_value, run};

const FUEL: u64 = 1_000_000;

fn programs(dir: &str) -> Vec<(PathBuf, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(dir);
    let mut paths: Vec<PathBuf> =
        std::fs::read_dir(dir).unwrap().map(|entry| entry.unwrap().path()).collect();
    paths.retain(|p| p.extension().is_some_and(|e| e == "troth"));
    paths.sort();
    paths.into_iter().map(|p| (p.clone(), std::fs::read_to_string(p).unwrap())).collect()
}

/// Every file starts with `// error: CODE`, and that is the only error.
#[test]
fn rejected_programs() {
    let programs = programs("tests/negative");
    assert!(programs.len() >= 40);
    for (path, src) in programs {
        let path = path.display();
        let want = src.lines().next().and_then(|l| l.strip_prefix("// error: ")).expect("a header");
        let diags = troth::compile(&src).err().unwrap_or_else(|| panic!("{path} was accepted"));
        let codes: Vec<&str> = diags.iter().map(|d| d.code).collect();
        assert_eq!(codes, [want], "{path}: {}", diags[0].message);
    }
}

/// `// run: FUNCTION ARGS.. => RESULT`, here and in Lean.
#[test]
fn expected_results() {
    let lean = Checker::find().unwrap();
    let mut runs = 0;
    for (path, src) in [programs("examples"), programs("tests/run")].concat() {
        let path = path.display();
        let c = troth::compile(&src).unwrap_or_else(|d| panic!("{path}: {d:?}"));
        assert_eq!(lean.well_typed(&c.core), Ok(true), "{path}");
        for line in src.lines().filter_map(|l| l.strip_prefix("// run: ")) {
            runs += 1;
            let (call, want) = line.split_once(" => ").expect("a result");
            let mut words = call.split_whitespace();
            let name = words.next().expect("a function");
            let f = c.program.fns.iter().position(|f| f.name == name).expect(name);
            let params = &c.program.fns[f].vars[..c.program.fns[f].params];
            let args: Vec<_> = words.zip(params).map(|(word, p)| parse_value(word, &p.ty).unwrap()).collect();
            assert_eq!(args.len(), params.len(), "{path}: {line}");

            let in_core = [(f, core_text(&args))];
            let core = lean.run(&c.core, &in_core, FUEL).unwrap().remove(0).expect("well-typed");
            let ours = run(&c.program, f, args, FUEL, false);
            let ours = match (ours.outcome, core.outcome) {
                (Outcome::Done(v), checker::Outcome::Done(text, _)) => {
                    assert_eq!(core_text(std::slice::from_ref(&v)), text, "{path}: {line}");
                    v.to_string()
                }
                (Outcome::Fault(fault, _), checker::Outcome::Fault(text)) => {
                    assert_eq!(fault.to_string(), text, "{path}: {line}");
                    text
                }
                (Outcome::Limit, checker::Outcome::Limit) => "limit".into(),
                (ours, core) => panic!("{path}: {line}: {ours:?}, but {core:?} in Lean"),
            };
            assert_eq!(ours, want, "{path}: {line}");
        }
    }
    assert!(runs > 100);
}

#[test]
fn core_variables_have_source_names() {
    let src = "struct P { x: i64, on: bool }
        fn f(mut p: P, a: [i64]) -> (i64, P) { let q = (p, 1); p.x = f(p, a).0; (q.1, p) }";
    let c = troth::compile(src).unwrap();
    let names = |vars: &[(u32, troth_core::Ty)]| {
        vars.iter().map(|(x, _)| c.names[0][*x as usize].as_str()).collect::<Vec<_>>()
    };
    assert_eq!(names(&c.core[0].params), ["old(p).x", "old(p).on", "a"]);
    assert_eq!(names(&c.core[0].rets), ["result.0", "result.1.x", "result.1.on"]);
    assert_eq!(names(&c.core[0].locals)[..5], ["q.0.x", "q.0.on", "q.1", "p.x", "p.on"]);
}
