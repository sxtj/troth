//! The programs in `examples/`, `frontend/`, `tests/run/` and `tests/negative/`.

use std::path::{Path, PathBuf};
use troth::checker::{self, Checker};
use troth::interp::{Outcome, Value, core_text, parse_args, parse_value, run};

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

/// `// run: FUNCTION ARGS.. => RESULT`, here and in Lean. After the result come the final values, as `; NAME = VALUE`.
#[test]
fn expected_results() {
    let lean = Checker::find().unwrap();
    let mut runs = 0;
    for (path, src) in [programs("examples"), programs("frontend"), programs("tests/run")].concat() {
        let path = path.display();
        let c = troth::compile(&src).unwrap_or_else(|d| panic!("{path}: {d:?}"));
        assert_eq!(lean.well_typed(&c.tree), Ok(true), "{path}");
        for line in src.lines().filter_map(|l| l.strip_prefix("// run: ")) {
            runs += 1;
            let (call, want) = line.split_once(" => ").expect("a result");
            let mut words = call.split_whitespace();
            let name = words.next().expect("a function");
            let f = c.program.fns.iter().position(|f| f.name == name).expect(name);
            let function = &c.program.fns[f];
            let args = parse_args(function, &words.collect::<Vec<_>>()).expect(line);
            let muts = &function.vars[function.vals..function.params];

            let in_core = [(f, core_text(&c.program, args.iter().zip(function.vars.iter().map(|p| &p.ty))))];
            let core = lean.run(&c.tree, &in_core, FUEL).unwrap().remove(0).expect("well-typed");
            let ours = run(&c.program, f, args, FUEL, false);
            let ours = match (ours.outcome, core.outcome) {
                (Outcome::Done(v, finals), checker::Outcome::Done(text, _)) => {
                    let results = [(&v, &function.ret)];
                    let finals = finals.iter().zip(muts);
                    let all = results.into_iter().chain(finals.clone().map(|(v, x)| (v, &x.ty)));
                    assert_eq!(core_text(&c.program, all), text, "{path}: {line}");
                    finals.fold(v.to_string(), |out, (v, x)| format!("{out}; {} = {v}", x.name))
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
fn permutations() {
    // Every place where it can be written, with and without an `if` inside.
    let src = "struct P { items: [i64], n: i64 }
        spec fn same(a: [i64], b: [i64]) -> bool { permutation(a, b) }
        spec fn either(c: bool, p: P, b: [i64]) -> [i64] { if c { p.items } else { b } }
        fn direct(a: [i64], b: [i64]) requires { permutation(a, b) } { }
        fn through(a: [i64], b: [i64]) requires { same(a, b) == true, same(b, a) } { }
        fn chosen(a: [i64], b: [i64])
            requires { permutation(either(a.len() < 0, P { n: 1, items: b }, a), b) } { }
        fn denied(a: [i64], b: [i64]) requires { !(permutation(a, b) ==> false) } { }";
    let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
    let bools = troth::compile("fn f(a: [bool], b: [bool]) requires { permutation(a, b) } { }").ok().unwrap();
    let ints = [
        ("[]", "[]", true),
        ("[1]", "[1]", true),
        ("[1]", "[2]", false),
        ("[]", "[0]", false),
        ("[1,2,3]", "[3,1,2]", true),
        ("[1,2,2]", "[2,1,2]", true),
        // The same elements, but not as often.
        ("[1,2,2]", "[1,1,2]", false),
        ("[1,2]", "[1,2,2]", false),
        // The same sum.
        ("[1,3]", "[2,2]", false),
        ("[-1,1]", "[1,-1]", true),
    ];
    let logic = [("[true,false]", "[false,true]", true), ("[true,false]", "[true,true]", false)];
    let lean = Checker::find().unwrap();
    for (c, cases) in [(&c, &ints[..]), (&bools, &logic[..])] {
        assert_eq!(lean.well_typed(&c.tree), Ok(true));
        for (f, function) in c.program.fns.iter().enumerate() {
            for (a, b, want) in cases {
                let args = [a, b].map(|text| parse_value(text, &function.vars[0].ty).unwrap()).to_vec();
                let in_core = core_text(&c.program, args.iter().zip(function.vars.iter().map(|v| &v.ty)));
                let core = lean.run(&c.tree, &[(f, in_core)], FUEL).unwrap().remove(0).unwrap();
                let ours = run(&c.program, f, args, FUEL, false);
                assert_eq!((ours.requires, core.req), (Ok(*want), *want), "{}: {a} {b}", function.name);
            }
        }
    }
}

/// Whole elements count, and outside of an array everything is 0, `false` or the first variant.
#[test]
fn contracts_about_structs_in_arrays() {
    let src = "struct P { x: i64, y: bool } enum E { A(bool), B(i64) }
        fn structs(a: [P], b: [P]) requires { permutation(a, b) } { }
        fn enums(a: [E], b: [E]) requires { permutation(a, b) } { }
        fn no_struct(a: [P], b: [P]) requires { a[-1] == P { x: 0, y: false }, b[b.len()] == a[a.len()], !a[9].y } { }
        fn no_enum(a: [E], b: [E])
            requires { a[-1] == E::A(false), b[b.len()] == a[9], match b[9] { E::A(on) => !on, E::B(_) => false } } { }";
    let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
    let lean = Checker::find().unwrap();
    assert_eq!(lean.well_typed(&c.tree), Ok(true));
    let array = |xs: &[(i128, bool)], enums: bool| {
        let element = |&(x, on): &(i128, bool)| match (enums, on) {
            (false, on) => Value::Tuple(vec![Value::Int(x), Value::Bool(on)]),
            (true, true) => Value::Variant(0, "A".into(), vec![Value::Bool(x != 0)]),
            (true, false) => Value::Variant(1, "B".into(), vec![Value::Int(x)]),
        };
        Value::Arr(xs.iter().map(element).collect::<Vec<_>>().into())
    };
    let (t, f) = (true, false);
    let cases: [(&[_], &[_], bool); 8] = [
        (&[], &[], true),
        (&[(1, t), (0, f)], &[(0, f), (1, t)], true),
        (&[(1, t), (0, f), (1, t)], &[(1, t), (1, t), (0, f)], true),
        // Each field alone is rearranged.
        (&[(1, t), (0, f)], &[(1, f), (0, t)], false),
        (&[(1, t), (1, t), (0, f)], &[(1, t), (0, f), (0, f)], false),
        (&[(1, t)], &[(1, f)], false),
        (&[(1, t)], &[(0, t)], false),
        (&[(0, f)], &[(0, f), (0, f)], false),
    ];
    for (a, b, permuted) in cases {
        for (i, function) in c.program.fns.iter().enumerate() {
            let args = [a, b].map(|xs| array(xs, i % 2 == 1)).to_vec();
            let in_core = core_text(&c.program, args.iter().zip(function.vars.iter().map(|v| &v.ty)));
            let lean = lean.run(&c.tree, &[(i, in_core)], FUEL).unwrap().remove(0).unwrap();
            let ours = run(&c.program, i, args, FUEL, false);
            let want = permuted || i > 1;
            assert_eq!((ours.requires, lean.req), (Ok(want), want), "{}: {a:?} {b:?}", function.name);
        }
    }
}

#[test]
fn core_variables_have_source_names() {
    let src = "struct P { x: i64, on: bool }
        fn f(mut p: P, a: [i64]) -> (i64, P) { let q = (p, 1); p.x = f(p, a).0; (q.1, p) }";
    let c = troth::compile(src).unwrap();
    let params = ["old(p).x", "old(p).on", "a"];
    let results = ["result.0", "result.1.x", "result.1.on"];
    let vars = ["p.x", "p.on", "a", "q.0.x", "q.0.on", "q.1"];
    assert_eq!(c.names[0], [&params[..], &results, &vars].concat());
    // The lowering in Lean uses the same order.
    let core = Checker::find().unwrap().core(&c.tree).unwrap();
    let program = troth_core::sexpr::parse(&core).unwrap();
    let core = &program[0].list().unwrap()[1].list().unwrap()[2..5];
    let numbers = |i: usize| -> Vec<usize> {
        core[i].list().unwrap()[1..].iter().map(|v| v.list().unwrap()[0].num().unwrap()).collect()
    };
    assert_eq!((numbers(0), numbers(2)), (vec![0, 1, 2], vec![3, 4, 5]));
    assert_eq!(numbers(1)[..6], [6, 7, 8, 9, 10, 11]);

    // `&mut` parameters come after the others, and their final values are results.
    let src = "fn f(a: &mut i64, b: i64, c: &mut [i64], mut d: bool) -> bool { let e = b; d }";
    let c = troth::compile(src).unwrap();
    let params = ["b", "old(d)", "old(a)", "old(c)"];
    let results = ["result", "final(a)", "final(c)"];
    assert_eq!(c.names[0], [&params[..], &results, &["b", "d", "a", "c", "e"]].concat());
    assert_eq!(c.program.fns[0].order, [2, 0, 3, 1]);

    // What is left of an enum in a `match` has variables too.
    let src = "enum E { A, B(i64), C([i64], bool) } fn f(e: E) -> E { match e { E::B(x) => E::A, _ => e } }";
    let c = troth::compile(src).unwrap();
    let e = |name: &str| {
        [" is A", " is B", ".B.0", ".C.0", ".C.1"].iter().map(|n| format!("{name}{n}")).collect::<Vec<_>>()
    };
    let rest =
        ["match is B", "match.B.0", "match.C.0", "match.C.1", "match.C.0", "match.C.1"].map(String::from);
    assert_eq!(c.names[0], [e("e"), e("result"), e("e"), vec!["x".into()], rest.to_vec()].concat());
    let core = Checker::find().unwrap().core(&c.tree).unwrap();
    let program = troth_core::sexpr::parse(&core).unwrap();
    let locals = program[0].list().unwrap()[1].list().unwrap()[3].list().unwrap();
    let last = locals.last().unwrap().list().unwrap()[0].num::<usize>().unwrap();
    assert!(last + 1 >= c.names[0].len());

    // More fields, and variants of which there are three on one side.
    let src = "enum E { A(i64, bool, [i64], u8), B, C, D(i64, bool, u8) } fn f(e: E) { }";
    let c = troth::compile(src).unwrap();
    let e =
        ["e is A or B", "e is A", "e.A.0", "e.A.1", "e.A.2", "e.A.3", "e is C", "e.D.0", "e.D.1", "e.D.2"];
    assert_eq!(c.names[0], [e, e].concat());
}

/// Enums of every small size: each variant needs an arm, in code and in specifications, and none can have two.
#[test]
fn arms_for_every_variant() {
    let code = |src: &str| troth::compile(src).err().map(|d| d.iter().map(|d| d.code).collect::<Vec<_>>());
    for n in 1..=8 {
        let variants: String = (0..n).map(|i| format!("V{i}(i64), ")).collect();
        let check = |arms: String, want: Option<&str>| {
            let of = format!("match e {{ {arms} }}");
            let in_code = format!("enum E {{ {variants} }} fn f(e: E) -> bool {{ {of} }}");
            let in_spec = format!("enum E {{ {variants} }} fn f(e: E) requires {{ {of} }} {{ }}");
            for src in [in_code, in_spec] {
                assert_eq!(code(&src), want.map(|c| vec![c]), "{src}");
            }
        };
        let arm = |i: usize| format!("E::V{i}(x) => x == {i}, ");
        let all = |keep: &dyn Fn(usize) -> bool| (0..n).filter(|i| keep(*i)).map(arm).collect::<String>();
        check(all(&|_| true), None);
        check(all(&|_| true) + "_ => true", Some("unreachable-arm"));
        for i in 0..n {
            check(all(&|j| j != i), Some("missing-arm"));
            check(all(&|j| j != i) + "_ => true", None);
            check(all(&|_| true) + &arm(i), Some("unreachable-arm"));
        }
    }
}

/// Whatever needs the value of something that always returns never goes on. What may go on isn't an error.
#[test]
fn code_after_something_that_returns() {
    let compile = |body: &str| {
        let src = format!(
            "enum E {{ A(i64), B }} struct S {{ x: i64 }} fn g(x: i64, y: i64) -> i64 {{ x }}
             fn f(c: bool, e: E) -> i64 {{ let mut a = [1, 2]; let mut x: i64 = 0; {body} prove 1 == 2; 3 }}"
        );
        troth::compile(&src).err().map(|d| d.iter().map(|d| d.code).collect::<Vec<_>>())
    };
    let r = "if c { return 1; } else { return 2; }";
    let m = "match e { E::A(n) => { return n; } E::B => { return 2; } }";
    for body in [
        format!("let y = {r};"),
        format!("let y: i64 = {m};"),
        format!("x = {r};"),
        format!("x = 1 + ({r});"),
        format!("x = if c {{ return 1; }} else {{ {r} }};"),
        format!("x = if c {{ x = {r}; 1 }} else {{ return 1; }};"),
        format!("a[1] = {r};"),
        format!("a = [0, {r}];"),
        format!("g({r}, 1);"),
        format!("g(1, {r});"),
        format!("let s = S {{ x: {r} }};"),
        format!("let v = E::A({r});"),
        format!("assert {r};"),
        "if (if c { return 1; } else { return 2; }) { }".to_string(),
        format!("if c {{ let y = {r}; }} else {{ return 1; }}"),
    ] {
        // Some are errors in the block itself, where the last line can't be reached either.
        assert_eq!(compile(&body), Some(vec!["unreachable-code"]), "{body}");
    }
    for body in [
        "if c { return 1; }",
        "x = if c { return 1; } else { 2 };",
        "x = match e { E::A(n) => n, E::B => { return 2; } };",
        "let b = c && if c { return 1; } else { return 2; };",
        "let b = c || if c { return 1; } else { return 2; };",
        "while c { return 1; }",
        "while true { }",
        "match e { E::A(n) => { return n; } _ => { } }",
    ] {
        assert_eq!(compile(body), None, "{body}");
    }
}
