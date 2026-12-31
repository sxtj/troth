//! Input that nobody would write. Every program is accepted or gets a diagnostic, and every run ends.
//! These tests run on the small stacks of test threads, on purpose.

use std::process::{Command, Output};
use troth::checker::Checker;
use troth::interp::{Outcome, SpecErr, run};
use troth::lexer::{Tok, lex};

/// The codes of the errors, after rendering them.
fn codes(src: &str) -> Vec<&'static str> {
    let diags = troth::compile(src).err().unwrap_or_default();
    for d in &diags {
        assert!(d.span.start <= d.span.end && d.span.end <= src.len());
        assert!(!troth::diag::render("f", src, d).is_empty());
    }
    troth::diag::json("rejected", None, src, &diags);
    diags.iter().map(|d| d.code).collect()
}

#[test]
fn deep_nesting() {
    let levels = 100_000;
    // What comes before, what is repeated, the innermost part, and what closes one level.
    let code = [
        ("(", "1", ")"),
        ("(1, ", "1", ")"),
        ("a[", "0", "]"),
        ("[", "1", "]"),
        ("[1, ", "1", "]"),
        ("[0; ", "1", "]"),
        ("[", "1", "; 2]"),
        ("f(", "1", ")"),
        ("-", "1", ""),
        ("!", "true", ""),
        ("if true { ", "1", " } else { 1 }"),
        ("if (", "true", ") { 1 } else { 1 }"),
        ("if true { 1 } else ", "{ 1 }", ""),
        ("S { x: ", "1", " }"),
        ("E::B(", "1", ")"),
        ("match ", "e", " { _ => 1 }"),
        ("match e { E::A => ", "1", ", _ => 1 }"),
        ("match e { E::A => { ", "1", " } _ => 1 }"),
        ("1 + ", "1", ""),
        ("1 * (", "1", ")"),
        ("true && ", "true", ""),
        ("permutation(a, ", "a", ")"),
        ("true ==> ", "true", ""),
        ("forall k in 0..1: ", "true", ""),
        ("forall k in ", "0..1: true", ""),
        ("", "1", " as i64"),
        ("", "a", ".len()"),
        ("", "a", ".x"),
        ("", "a", ".0"),
        ("", "a", "[0]"),
        ("while true { ", "", " }"),
        ("{", "", "}"),
    ];
    let places = [
        ("struct S { x: i64 } enum E { A, B(i64) } fn f(a: [i64], e: E) -> i64 { ", " }"),
        ("struct S { x: i64 } enum E { A, B(i64) } fn f(a: [i64], e: E) requires { ", " } { }"),
        ("fn f(a: [i64]) { while true decreases ", " { } }"),
        ("spec fn p(a: [i64]) -> i64 { ", " }"),
    ];
    for (before, after) in places {
        for (open, middle, close) in code {
            let (opened, closed) = (open.repeat(levels), close.repeat(levels));
            assert_eq!(codes(&format!("{before}{opened}{middle}{closed}{after}")).len(), 1, "{open}");
            // Unterminated.
            assert_eq!(codes(&format!("{before}{opened}")).len(), 1, "{open}");
        }
    }
    for (open, close) in [("[", "]"), ("(", ")"), ("(i64, ", ")")] {
        let ty = format!("{}i64{}", open.repeat(levels), close.repeat(levels));
        assert_eq!(codes(&format!("fn f(a: {ty}) {{ }}")), ["nesting-too-deep"]);
    }
    // Chains inside the first operand of chains.
    let quadratic = (0..150).fold("1".to_string(), |e, _| format!("({e}{})", " + 1".repeat(150)));
    assert_eq!(codes(&format!("fn f() -> i64 {{ {quadratic} }}")), ["nesting-too-deep"]);
}

/// Just within the limit, every pass and the checker have to cope.
#[test]
fn nesting_that_is_allowed() {
    let deep = |open: &str, close: &str, n| format!("{}1{}", open.repeat(n), close.repeat(n));
    let src = format!(
        "enum E {{ A, B(i64), C, D }}
         fn m(e: E) -> i64 {{ {} }} fn n(e: E) requires {{ {} > 0 }} {{ }}
         fn a() -> i64 {{ {} }} fn b(c: bool) -> i64 {{ {} }} fn c() -> i64 {{ {} }}
         fn d(x: i64) requires {{ {} < 1 }} {{ prove {} true; }}
         fn e(a: [i64]) -> bool requires {{ a.len() > 0 }} {{ {} a[0] < 9 }}",
        deep("match e { E::A => { ", " } E::B(x) => x, E::C => 1, E::D => 2 }", 60),
        deep("match e { E::A => ", ", E::B(_) => 3, E::C => 1, E::D => 2 }", 60),
        deep("(1 - ", ")", 95),
        deep("if c { ", " } else { 2 }", 60),
        "1 - ".repeat(190) + "1",
        "x + ".repeat(150) + "x",
        "forall k in 0..1: ".to_string() + &"x > 1 ==> ".repeat(180),
        // Only the higher side of an operator counts.
        "a[0] * 2 > 0 || ".repeat(190),
    );
    let c = troth::compile(&src).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    // Spec functions multiply the depth.
    let mut src = "spec fn p0(x: i64) -> i64 { x }".to_string();
    for i in 1..200 {
        src += &format!(" spec fn p{i}(x: i64) -> i64 {{ 1 + p{}(x) }}", i - 1);
    }
    let c = troth::compile(&format!("{src} fn f(x: i64) requires {{ p199(x) > 0 }} {{ }}")).unwrap();
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    let src = format!("{src} fn f(x: i64) requires {{ {}x{} > 0 }} {{ }}", "p199(".repeat(9), ")".repeat(9));
    assert_eq!(codes(&src), ["spec-too-large"]);
}

#[test]
fn large_programs() {
    let n = 5_000;
    let numbered = |f: fn(usize) -> String| (1..n).map(f).collect::<String>();
    let accepted = [
        format!("fn f() {{ let mut x = 0; {} }}", "x = 1; ".repeat(20 * n)),
        format!("fn f() {{ {} }}", numbered(|i| format!("let x{i} = {i}; "))),
        format!("fn f0() {{ }} {}", numbered(|i| format!("fn f{i}() {{ f{}(); }} ", i - 1))),
        format!("{} fn f{n}() {{ }}", numbered(|i| format!("fn f{i}() {{ f{}(); }} ", i + 1))),
        format!("fn f(x: i64) requires {{ {} }} {{ }}", "x > 1, ".repeat(n)),
        format!("fn f({}) {{ }}", (0..200).map(|i| format!("x{i}: i64, ")).collect::<String>()),
        format!("fn f() -> u64 {{ [{}].len() }}", "1, ".repeat(200)),
        format!("fn g() -> i64 {{ 1 }} fn f() -> u64 {{ [{}].len() }}", "g(), ".repeat(200)),
        String::new(),
        "// nothing".into(),
        "\u{feff}".replace('\u{feff}', "\n\t\r\n"),
    ];
    for src in accepted {
        assert_eq!(codes(&src), [""; 0], "{:.200}", src);
        // Printing recurses too.
        troth_core::source::program(&troth::compile(&src).ok().unwrap().tree);
    }
    let params = (0..20 * n).map(|i| format!("x{i}: i64, ")).collect::<String>();
    for src in [
        format!("fn f() -> u64 {{ [{}].len() }}", "1, ".repeat(20 * n)),
        format!("fn f({params}) {{ }}"),
        format!(
            "spec fn p({params}) -> bool {{ true }} fn f() requires {{ p({}) }} {{ }}",
            "1, ".repeat(20 * n)
        ),
    ] {
        assert_eq!(codes(&src), ["list-too-long"]);
    }
    let structs = numbered(|i| format!("struct S{} {{ x: S{i} }} ", i - 1));
    assert_eq!(codes(&format!("{structs} struct S{} {{ x: i64 }}", n - 1)), ["type-too-large"]);
    let doubled = "fn f(a: i64) { let x0 = (a, a); ".to_string()
        + &numbered(|i| format!("let x{i} = (x{}, x{}); ", i - 1, i - 1));
    assert_eq!(codes(&(doubled + "}")), ["type-too-large"]);
    // A type can have as many variants as parts. Every one of them is in the tree.
    let variants =
        |n: usize| format!("enum E {{ {} }}", (0..n).map(|i| format!("V{i}, ")).collect::<String>());
    let arms = (0..255).map(|i| format!("E::V{i} => {i}, ")).collect::<String>();
    let all = format!(
        "{} fn f(e: E) -> i64 requires {{ match e {{ {arms} }} > 3 }} {{ match e {{ {arms} }} }}",
        variants(255)
    );
    let c = troth::compile(&all).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    // Every `_` is there for each of about seven groups of variants, and each group needs a variable of its own.
    let wild = |n: usize, depth: usize| {
        let arms = (0..depth).fold("let x = E::V9;".to_string(), |b, i| {
            format!("match e {{ E::V{i} => {{ }}, _ => {{ {b} }} }}")
        });
        format!("{} fn f(e: E) {{ {arms} }}", variants(n))
    };
    let c = troth::compile(&wild(32, 3)).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    for depth in [3, 4, 8, 60] {
        assert_eq!(codes(&wild(255, depth)), ["program-too-large"]);
    }
    assert_eq!(codes(&variants(256)), ["type-too-large"]);
    let enums = numbered(|i| format!("enum E{} {{ A, B(E{i}) }} ", i - 1));
    assert_eq!(codes(&format!("{enums} enum E{} {{ A }}", n - 1)), ["type-too-large"]);
    // 100 parts, which count three times for a `&mut` parameter: 9,900 and 10,200.
    let refs = |n: usize| {
        let params: String = (0..n).map(|i| format!("p{i}: &mut S, ")).collect();
        let fields: String = (0..100).map(|i| format!("x{i}: bool, ")).collect();
        format!("struct S {{ {fields} }} fn f({params}) {{ }}")
    };
    assert_eq!(codes(&refs(33)), [""; 0]);
    assert_eq!(codes(&refs(34)), ["program-too-large"]);
    // They are compared with each other.
    let elements = |n: usize| {
        let params: String = (0..n).map(|i| format!("p{i}: &mut i64, ")).collect();
        let args: String = (0..n).map(|i| format!("&mut a[{i}], ")).collect();
        format!("fn f({params}) {{ }} fn g(mut a: [i64]) {{ f({args}); }}")
    };
    let c = troth::compile(&elements(32)).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    assert_eq!(codes(&elements(33)), ["list-too-long"]);
    // In an array of structs, an element has as many terms as fields, but a field or the length is only one.
    let claims = |n: usize, claim: &str| {
        let fields: String = (0..200).map(|i| format!("x{i}: u8, ")).collect();
        let claims = format!("{claim}, ").repeat(n);
        format!(
            "struct S {{ {fields} }} fn f(a: [S], b: [S], i: u64) requires {{ i < a.len(), i < b.len(), {claims} }} {{ }}"
        )
    };
    for (n, claim) in [(200, "a[i] == b[i]"), (2000, "a[i].x9 == b[i].x7"), (2000, "a.len() == b.len()")] {
        let c = troth::compile(&claims(n, claim)).unwrap_or_else(|d| panic!("{claim}: {d:?}"));
        assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true), "{claim}");
    }
    assert_eq!(codes(&claims(2000, "a[i] == b[i]")), ["spec-too-large"]);
    assert_eq!(codes(&claims(2000, "a == b")), ["spec-too-large"]);
    // A field that is a struct has as many as that struct.
    let nested = claims(2000, "a[i].s == b[i].s")
        .replace("fn f(a: [S], b: [S]", "struct T { n: u8, s: S } fn f(a: [T], b: [T]");
    assert_eq!(codes(&nested), ["spec-too-large"]);
    // A permutation is about all columns of both arrays.
    let c = troth::compile(&claims(200, "permutation(a, b)")).unwrap_or_else(|d| panic!("{d:?}"));
    assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    assert_eq!(codes(&claims(6000, "permutation(a, b)")), ["spec-too-large"]);
    // The limit for elements of a literal is one for the integers in them. An enum has those of all variants.
    let literal = |fields: usize, elements: usize| {
        let fields: String = (0..fields).map(|i| format!("x{i}: u8, ")).collect();
        let elements = "s, ".repeat(elements);
        format!("struct S {{ {fields} }} fn f(s: S) -> u64 {{ [{elements}].len() }}")
    };
    for (fields, elements) in [(1, 200), (10, 20), (199, 1)] {
        let c = troth::compile(&literal(fields, elements)).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    }
    for (fields, elements) in [(1, 201), (10, 21), (201, 1), (200, 200_000)] {
        assert_eq!(codes(&literal(fields, elements)), ["list-too-long"]);
    }
    let variants = "enum E { A(i64, i64, i64), B(i64, i64, i64), C(i64, i64, i64) } fn f() -> u64";
    assert_eq!(codes(&format!("{variants} {{ [{}].len() }}", "E::A(1, 2, 3), ".repeat(18))), [""; 0]);
    assert_eq!(
        codes(&format!("{variants} {{ [{}].len() }}", "E::A(1, 2, 3), ".repeat(19))),
        ["list-too-long"]
    );
    // Elements with many fields as arguments, and many fields of one element.
    let arguments = |n: usize, ty: &str, arg: &dyn Fn(usize) -> String| {
        let fields: String = (0..200).map(|i| format!("x{i}: u8, ")).collect();
        let params: String = (0..n).map(|i| format!("p{i}: &mut {ty}, ")).collect();
        let args: String = (0..n).map(arg).collect();
        format!(
            "struct S {{ {fields} }} fn f({params}) {{ }} fn g(mut a: [S]) requires {{ a.len() > 40 }} {{ f({args}); }}"
        )
    };
    let elements = arguments(8, "S", &|i| format!("&mut a[{i}], "));
    let parts = arguments(32, "u8", &|i| format!("&mut a[7].x{i}, "));
    for src in [elements, parts] {
        let c = troth::compile(&src).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
    }
    // An element that goes through a spec function keeps its size, and the tree has the type of an element at each read.
    let program = |fields: usize, claim: &str| {
        let fields: String = (0..fields).map(|i| format!("x{i}: u8, ")).collect();
        format!(
            "struct S {{ {fields} }} spec fn next(a: [S], s: S) -> S {{ a[s.x1] }} spec fn first(a: [S]) -> u8 {{ a[0].x0 }}
            fn f(a: [S], s: S) requires {{ {claim} }} {{ }}"
        )
    };
    let calls = (0..12).fold("s".to_string(), |s, _| format!("next(a, {s})"));
    assert_eq!(codes(&program(10, &format!("{calls}.x2 == 1"))), [""; 0]);
    let reads = "first(a) == 0, ".repeat(4000);
    assert_eq!(codes(&program(10, &reads)), [""; 0]);
    assert_eq!(codes(&program(250, &reads)), ["spec-too-large"]);
    let equal = (0..60).fold("b".to_string(), |e, _| format!("({e} == b)"));
    assert_eq!(codes(&format!("fn f(b: bool) requires {{ {equal} }} {{ }}")), ["spec-too-large"]);
    let ifs = "(if b { 1 } else { 2 }) + ".repeat(60);
    assert_eq!(codes(&format!("fn f(b: bool) requires {{ {ifs} 1 > 0 }} {{ }}")), ["spec-too-large"]);
}

#[test]
fn strange_text() {
    for literal in ["0x", "0b1", "1_000x", "0xg", "1e5", "1.5", "0x_"] {
        assert_eq!(codes(&format!("fn f() -> i64 {{ {literal} }}")).len(), 1, "{literal}");
    }
    let digits = "9".repeat(100_000);
    assert_eq!(codes(&format!("fn f() -> i64 {{ {digits} }}")), ["literal-out-of-range"]);
    assert_eq!(codes(&format!("fn f(t: (i64, i64)) -> i64 {{ t.{digits} }}")).len(), 1);
    // The largest literal of the lexer, negated and used in arithmetic.
    let max = i128::MAX;
    assert_eq!(codes(&format!("fn f() {{ prove -{max} - {max} < {max} * {max}; }}")), [""; 0]);
    for src in ["\u{0}", "é", "fn é() {}", "fn f() { \u{202e} }", "\u{feff}fn f() { }", "'", "#", "@", "fn"]
    {
        assert_eq!(codes(src).len(), 1, "{src:?}");
    }
}

/// Every prefix of the examples, and every example with a few tokens replaced or removed.
#[test]
fn damaged_programs() {
    let lean = Checker::find().unwrap();
    let mut seed = 1u64;
    let mut random = |n: usize| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (seed >> 33) as usize % n
    };
    let mut accepted = 0;
    for name in
        ["array_ops", "binary_search", "bounded", "ledger", "prefix_sums", "ring_buffer", "sort", "orders"]
    {
        let path = format!("{}/../../examples/{name}.troth", env!("CARGO_MANIFEST_DIR"));
        let src = std::fs::read_to_string(path).unwrap();
        for (end, _) in src.char_indices() {
            codes(&src[..end]);
        }
        let kinds: Vec<Tok> = lex(&src).unwrap().into_iter().map(|t| t.0).collect();
        let toks: Vec<&str> = lex(&src).unwrap().iter().map(|(_, span)| &src[span.start..span.end]).collect();
        for _ in 0..1000 {
            let mut damaged = toks.clone();
            for _ in 0..1 + random(2) {
                let at = random(damaged.len());
                let from = random(toks.len());
                match random(6) {
                    0 => drop(damaged.remove(at)),
                    1 => damaged.insert(at, toks[from]),
                    2 => damaged[at] = toks[from],
                    // Likelier to compile: another token of the same kind.
                    _ => {
                        if let Some(i) = (0..toks.len()).find(|i| toks[*i] == damaged[at]) {
                            let same =
                                |k: &Tok| std::mem::discriminant(k) == std::mem::discriminant(&kinds[i]);
                            let after = (from..toks.len()).find(|j| same(&kinds[*j]));
                            damaged[at] = after.map_or(damaged[at], |j| toks[j]);
                        }
                    }
                }
            }
            let damaged = damaged.join(" ");
            if let Ok(c) = troth::compile(&damaged) {
                accepted += 1;
                assert_eq!(lean.well_typed(&c.tree), Ok(true), "{damaged}");
            } else {
                codes(&damaged);
            }
        }
    }
    println!("{accepted} damaged programs were accepted");
    // Otherwise this only tests the parser.
    assert!(accepted > 50, "{accepted}");
}

#[test]
fn runs_end() {
    let shapes = [
        "fn main() -> i64 { main() }",
        "fn main() -> i64 { 1 + main() }",
        "fn main() { while true { } }",
        "fn main() { while true { main(); } }",
        // Arrays that would fill the memory, and copies of them.
        "fn main() -> i64 { let a = [0; 10000]; main() + a[0] }",
        "fn main() { while true { let a = [0; 10000]; } }",
        "fn f(mut a: [i64]) -> i64 { a[0] = 1; f(a) + a[0] } fn main() -> i64 { f([0; 10000]) }",
        "fn main() { let a = [0; 10000]; while true { let mut b = a; b[0] = 1; } }",
        "fn main() -> i64 { let x = if true { (main(), 1).0 } else { 2 }; x }",
        "fn f(x: (i64, i64)) -> (i64, i64) { f((x.1, f(x).0)) } fn main() -> (i64, i64) { f((1, 2)) }",
    ];
    for src in shapes {
        let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
        let main = c.program.fns.len() - 1;
        assert_eq!(run(&c.program, main, vec![], 3_000_000, true).outcome, Outcome::Fuel, "{src}");
    }
    // A specification that takes forever, and one that leaves `i128`.
    let max = i128::MAX;
    for spec in [format!("forall k in 0..{max}: k >= 0"), format!("{max} + 1 > 0")] {
        let c = troth::compile(&format!("fn main() requires {{ {spec} }} {{ }}")).ok().unwrap();
        let result = run(&c.program, 0, vec![], 1_000_000, true);
        assert!(result.requires.is_err(), "{spec}");
    }
    let compares = "fn main() -> [i64] ensures { forall k in 0..1000000: result == result } { [0; 10000] }";
    let result = run(&troth::compile(compares).ok().unwrap().program, 0, vec![], 3_000_000, true);
    assert_eq!(result.ensures, Some(Err(SpecErr::Fuel)));
}

fn troth(args: &[&str]) -> (Option<i32>, String, String) {
    let Output { status, stdout, stderr } =
        Command::new(env!("CARGO_BIN_EXE_troth")).args(args).output().unwrap();
    let text = |bytes| String::from_utf8(bytes).unwrap();
    (status.code(), text(stdout), text(stderr))
}

#[test]
fn command_line() {
    let dir = std::env::temp_dir().join(format!("troth-cli-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = |name: &str, bytes: &[u8]| {
        std::fs::write(dir.join(name), bytes).unwrap();
        dir.join(name).to_str().unwrap().to_string()
    };
    let empty = file("empty", b"");
    let binary = file("binary", b"fn f() { \xff\xfe }");
    let bad = file("bad", b"fn f() -> i64 {\n  \"x\n}");
    let good = file("good", b"fn main(x: u8, a: [i64]) -> i64 { a[x] }\nfn g(t: (i64, i64)) { }");

    assert_eq!(troth(&["check", &empty]).0, Some(0));
    assert_eq!(troth(&["check", &empty, "--json"]).1, "{\"status\":\"ok\",\"diagnostics\":[]}\n");
    assert_eq!(troth(&["run", &empty]).0, Some(2));
    let (code, json, _) = troth(&["check", &bad, "--json"]);
    let want = "{\"status\":\"rejected\",\"diagnostics\":[{\"code\":\"unexpected-character\",\
                \"message\":\"unexpected character '\\\"'\",\
                \"line\":2,\"col\":3,\"end_line\":2,\"end_col\":4}]}\n";
    assert_eq!((code, json.as_str()), (Some(1), want));
    for args in [
        &[][..],
        &["frobnicate"],
        &["check"],
        &["check", "/no/such/file"],
        &["check", &binary],
        &["core", &binary],
        &["run", &binary],
        &["check", dir.to_str().unwrap()],
        &["run", &good, "main"],
        &["run", &good, "main", "256", "[]"],
        &["run", &good, "main", "true", "[]"],
        &["run", &good, "main", "1", "[1"],
        &["run", &good, "main", "1", "[1,,2]"],
        &["run", &good, "g", "(1,2)"],
        &["run", &good, "missing"],
    ] {
        let (code, out, message) = troth(args);
        assert_eq!((code, out.as_str()), (Some(2), ""), "{args:?}");
        assert!(!message.is_empty() && !message.contains("panicked"), "{args:?}: {message}");
    }
    // Also without an answer there is JSON, for whoever reads it.
    for args in
        [&["check", "/no/such/file", "--json"][..], &["prove", &binary, "--json"], &["prove", "--json"]]
    {
        let (code, out, message) = troth(args);
        let message = message.trim_end().replace('\n', "\\u000a");
        let want = format!("{{\"status\":\"failed\",\"message\":\"{message}\",\"diagnostics\":[]}}\n");
        assert_eq!((code, out), (Some(2), want), "{args:?}");
    }
    assert_eq!(troth(&["run", &good, "1", "[4,-5]"]), (Some(0), "-5\n".into(), String::new()));
    let (code, _, message) = troth(&["run", &good, "main", "2", "[4,5]"]);
    assert_eq!(code, Some(1));
    assert!(message.contains("good:1:35: fault: bounds"), "{message}");
    let huge = file("huge", b"fn main() -> u64 { [0; 9223372036854775807].len() }");
    let (code, out, message) = troth(&["run", &huge]);
    assert_eq!((code, out.as_str()), (Some(1), ""));
    assert!(message.contains("more than 10000 elements"), "{message}");
    std::fs::remove_dir_all(dir).unwrap();
}
