//! `troth prove --approved`: which changes of a program are noticed, and that nothing else decides.

use std::path::{Path, PathBuf};
use std::process::Command;
use troth::approved::{Approved, contracts};
use troth::checker::Checker;
use troth::sha256;

const ACCOUNT: &str = "const MAX: u64 = 100;
struct Limits { most: u64, least: u64 }
struct Acc { bal: u64, limits: Limits }
enum Fee { None, Fixed(u64, bool), Free }
/// Only used through `ok`.
spec fn below(a: Acc) -> bool { a.bal <= a.limits.most }
spec fn ok(a: Acc) -> bool { below(a) && a.limits.most <= MAX }
spec fn empty() -> Acc { Acc { bal: 0, limits: Limits { most: 0, least: 0 } } }
fn deposit(a: &mut Acc, n: u64) -> bool
    requires { ok(a) }
    ensures {
        ok(final(a)),
        result ==> final(a).bal == old(a).bal + n && final(a).limits == old(a).limits,
        !result ==> final(a) == old(a)
    }
{
    if n <= a.limits.most - a.bal { a.bal = a.bal + n; true } else { false }
}
fn count(n: u64) -> u64
    ensures { result == n }
{
    let mut i: u64 = 0;
    while i < n invariant { i <= n } decreases n - i { i = i + 1; }
    i
}
fn sum(a: [u8], i: u64) -> u64
    requires { i <= a.len(), a.len() <= 1000 }
    ensures { result <= (a.len() - i) * 255 }
    decreases a.len() - i
{
    if i == a.len() { 0 } else { let r = sum(a, i + 1); r + a[i] as u64 }
}
fn twice(a: [u8]) -> u64
    requires { a.len() <= 1000 }
{
    count(7);
    sum(a, 0)
}
fn fee(f: Fee, a: &mut u64, b: u64) -> u64 ensures { final(a) == b, b >= 5 ==> result == 5 } {
    a = b;
    if b < 5 { return 0; }
    match f { Fee::Fixed(n, on) => 5, _ => 5 }
}
";

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("troth-approved-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

/// Exit code, standard output and standard error.
fn troth(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_troth")).args(args).current_dir(dir).output().unwrap();
    let [stdout, stderr] = [out.stdout, out.stderr].map(|bytes| String::from_utf8(bytes).unwrap());
    (out.status.code().unwrap(), stdout, stderr)
}

fn changed(text: &str, changes: &[(&str, &str)]) -> String {
    changes.iter().fold(text.to_string(), |text, (from, to)| {
        assert!(text.contains(from), "{from}");
        text.replace(from, to)
    })
}

/// The approved file with these functions of a program.
fn approve(src: &str, names: &[&str]) -> String {
    contracts(src, &troth::compile(src).unwrap_or_else(|d| panic!("{d:?}")), names)
}

const ALL: [&str; 5] = ["deposit", "count", "sum", "twice", "fee"];

/// Proves `new`, which has to hold on its own, against `file`. Returns the codes of all errors, and what was printed. In every way to call it, an
/// error means that nothing looks verified.
fn errors(dir: &Path, new: &str, file: &str) -> (Vec<String>, String) {
    std::fs::write(dir.join("new.troth"), new).unwrap();
    std::fs::write(dir.join("old.contracts"), file).unwrap();
    // From a run that was accepted.
    std::fs::write(dir.join("good.troth"), "fn f() { }").unwrap();
    assert_eq!(troth(dir, &["prove", "good.troth", "--evidence", "ev"]).0, 0);
    let alone = troth(dir, &["prove", "new.troth"]);
    assert_eq!(alone.0, 0, "{}\n{new}", alone.1);
    let (code, out, err) = troth(dir, &["prove", "new.troth", "--approved", "old.contracts"]);
    let text = err + &out;
    let codes: Vec<String> = text
        .lines()
        .filter_map(|l| Some(l.split_once(": error[")?.1.split_once(']')?.0.to_string()))
        .collect();
    let args = ["prove", "new.troth", "--evidence", "ev", "--approved", "old.contracts", "--json"];
    let (json_code, json, _) = troth(dir, &args);
    assert_eq!(code, json_code, "{text}\n{json}");
    assert_eq!(code, !codes.is_empty() as i32, "{text}");
    assert_eq!(text.replace("NOT verified", "").contains("verified"), code == 0, "{text}");
    assert_eq!(json.contains("\"status\":\"verified\""), code == 0, "{json}");
    assert_eq!(std::fs::read_dir(dir.join("ev")).unwrap().count(), if code == 0 { 3 } else { 0 });
    codes.iter().for_each(|code| assert!(json.contains(&format!("\"{code}\"")), "{code} in {json}"));
    (codes, text)
}

#[test]
fn what_counts_as_a_change() {
    let dir = scratch("changes");
    let file = approve(ACCOUNT, &ALL);
    // The new program, and the error, if there is one.
    type Case = (&'static str, &'static [(&'static str, &'static str)], Option<&'static str>);
    let cases: &[Case] = &[
        ("nothing", &[], None),
        (
            "stronger requires",
            &[("requires { ok(a) }", "requires { ok(a), n < 50 }")],
            Some("approved-requires"),
        ),
        (
            "requires where there was none",
            &[("fn count(n: u64) -> u64\n", "fn count(n: u64) -> u64 requires { n < 9 }\n")],
            Some("approved-requires"),
        ),
        ("weaker ensures", &[(",\n        !result ==> final(a) == old(a)", "")], Some("approved-ensures")),
        ("no ensures", &[("    ensures { result == n }\n", "")], Some("approved-ensures")),
        (
            "spec fn",
            &[
                ("a.limits.most <= MAX }", "a.limits.most <= MAX && a.bal < 9 }"),
                ("if n <= a.limits.most - a.bal {", "if n <= a.limits.most - a.bal && a.bal + n < 9 {"),
            ],
            Some("approved-requires"),
        ),
        (
            "spec fn behind another one",
            &[
                ("a.bal <= a.limits.most }", "true }"),
                (
                    "if n <= a.limits.most - a.bal {",
                    "if a.bal <= a.limits.most && n <= a.limits.most - a.bal {",
                ),
            ],
            Some("approved-ensures"),
        ),
        // The limit doesn't change, so it is still at most 100.
        ("larger constant", &[("MAX: u64 = 100", "MAX: u64 = 200")], None),
        ("smaller constant", &[("MAX: u64 = 100", "MAX: u64 = 50")], Some("approved-requires")),
        (
            "narrower parameter",
            &[("fn count(n: u64) -> u64", "fn count(n: u8) -> u64"), ("i < n i", "i < n as u64 i")],
            Some("approved-type"),
        ),
        (
            "other result",
            &[
                ("fn count(n: u64) -> u64", "fn count(n: u64) -> i64"),
                ("    i\n", "    if i < 9 { 1 } else { 2 }\n"),
                ("{ result == n }", "{ result > 0 }"),
            ],
            Some("approved-type"),
        ),
        (
            "no result",
            &[("fn twice(a: [u8]) -> u64", "fn twice(a: [u8])"), ("    sum(a, 0)\n", "")],
            Some("approved-type"),
        ),
        ("one parameter more", &[("fn twice(a: [u8])", "fn twice(a: [u8], b: u8)")], Some("approved-type")),
        (
            "other order of a reference and a value",
            &[("a: &mut u64, b: u64", "b: u64, a: &mut u64")],
            Some("approved-type"),
        ),
        (
            "other order of values",
            &[
                ("sum(a: [u8], i: u64)", "sum(i: u64, a: [u8])"),
                ("sum(a, i + 1)", "sum(i + 1, a)"),
                ("sum(a, 0)", "sum(0, a)"),
            ],
            Some("approved-type"),
        ),
        (
            "by value",
            &[("a: &mut u64, b", "a: u64, b"), ("final(a) == b, ", ""), ("    a = b;\n", "")],
            Some("approved-type"),
        ),
        (
            "by reference",
            &[
                ("fn count(n: u64)", "fn count(n: &mut u64)"),
                ("{ result == n }", "{ result == old(n), final(n) == old(n) }"),
                ("    count(7);", "    let mut m: u64 = 7;\n    count(&mut m);"),
            ],
            Some("approved-type"),
        ),
        (
            "fields change places",
            &[("bal: u64, limits: Limits }", "limits: Limits, bal: u64 }")],
            Some("approved-type"),
        ),
        (
            "nested fields change places",
            &[("most: u64, least: u64 }", "least: u64, most: u64 }")],
            Some("approved-type"),
        ),
        ("other name of a field", &[("least", "lowest")], Some("approved-type")),
        ("other name of a type", &[("Limits", "Bounds")], Some("approved-type")),
        (
            "one field more",
            &[
                ("struct Limits { most", "struct Limits { more: bool, most"),
                ("Limits { most: 0", "Limits { more: true, most: 0"),
            ],
            Some("approved-type"),
        ),
        ("narrower field", &[("least: u64", "least: u8")], Some("approved-type")),
        (
            "variants change places",
            &[("{ None, Fixed(u64, bool), Free }", "{ Free, Fixed(u64, bool), None }")],
            Some("approved-type"),
        ),
        (
            "fields of a variant change places",
            &[("Fixed(u64, bool)", "Fixed(bool, u64)")],
            Some("approved-type"),
        ),
        ("no measure of a recursion", &[("    decreases a.len() - i\n", "")], Some("approved-partial")),
        ("no measure of a loop", &[(" decreases n - i", "")], Some("approved-partial")),
        ("a loop that never ends", &[("    i\n", "    while true { }\n    i\n")], Some("approved-partial")),
        ("other name", &[("deposit", "deposit2")], Some("approved-missing")),
        (
            "only a spec fn",
            &[
                ("fn deposit(", "fn deposit2("),
                ("spec fn empty()", "spec fn deposit() -> bool { true }\nspec fn empty()"),
            ],
            Some("approved-missing"),
        ),
        ("weaker requires", &[("a.len() <= 1000 }\n    ensures", "a.len() <= 2000 }\n    ensures")], None),
        (
            "stronger ensures",
            &[(
                "!result ==> final(a) == old(a)\n",
                "!result ==> final(a) == old(a) && n > old(a).limits.most - old(a).bal\n",
            )],
            None,
        ),
        (
            "other words",
            &[
                ("{ a.bal <= a.limits.most }", "{ !(a.limits.most < a.bal) }"),
                ("<= MAX }", "<= 100 }"),
                ("const MAX: u64 = 100;\n", ""),
            ],
            None,
        ),
        (
            "other names of parameters",
            &[
                ("fn count(n: u64)", "fn count(upto: u64)"),
                ("result == n }", "result == upto }"),
                (
                    "while i < n invariant { i <= n } decreases n - i",
                    "while i < upto invariant { i <= upto } decreases upto - i",
                ),
            ],
            None,
        ),
        (
            "a parameter that can be assigned",
            &[
                ("fn count(n: u64)", "fn count(mut n: u64)"),
                ("result == n }", "result == old(n) }"),
                ("{ i <= n }", "{ i <= n, n == old(n) }"),
            ],
            None,
        ),
        ("a new function", &[("fn twice", "fn new() { }\nfn twice")], None),
        (
            "a new type and a new constant",
            &[("struct Acc", "const NEW: u8 = 1;\nstruct New { x: Acc }\nstruct Acc")],
            None,
        ),
        (
            "other spec fns",
            &[("spec fn empty() -> Acc { Acc { bal: 0, limits: Limits { most: 0, least: 0 } } }\n", "")],
            None,
        ),
    ];
    for (name, changes, want) in cases {
        let (codes, text) = errors(&dir, &changed(ACCOUNT, changes), &file);
        let want: Vec<&str> = want.iter().copied().collect();
        let mut found: Vec<&str> = codes.iter().map(String::as_str).collect();
        found.dedup();
        assert_eq!(found, want, "{name}: {text}");
    }
    // The measure of `count` is also missing in `twice`, which calls it, and the message is about both.
    let (codes, text) = errors(&dir, &changed(ACCOUNT, &[(" decreases n - i", "")]), &file);
    assert!(
        codes.len() == 2 && text.contains("`count` may never") && text.contains("`twice` may never"),
        "{text}"
    );
    // Unless that was allowed.
    let some = file.replace("fn count", "partial fn count");
    assert_eq!(errors(&dir, &changed(ACCOUNT, &[(" decreases n - i", "")]), &some).0, ["approved-partial"]);
    let both = some.replace("fn twice", "partial fn twice");
    let (codes, text) = errors(&dir, &changed(ACCOUNT, &[(" decreases n - i", "")]), &both);
    assert!(codes.is_empty(), "{text}");
    // It can return now, and that is fine.
    assert!(errors(&dir, ACCOUNT, &both).0.is_empty());
    std::fs::remove_dir_all(dir).unwrap();
}

/// What isn't in the program any more, and types that only the contracts use.
#[test]
fn types_are_compared_by_name_and_not_by_number() {
    let dir = scratch("types");
    // `A` and `B` look the same in the tree, and so do `S` and `T`.
    let old = "struct A { x: u64, y: u64 } struct B { x: u64, y: u64 }
        enum S { L(u64), R(u64) } enum T { L(u64), R(u64) }
        struct Only { a: B, b: [A] }
        spec fn first(o: Only) -> u64 { o.a.x }
        fn f(a: A) -> B ensures { result.x == first(Only { b: [a][0], a: B { y: a.y, x: a.x } }) } { B { x: a.x, y: 0 } }
        fn g(s: S, t: (T, [A])) -> u64 ensures { match s { S::L(n) => result == n, S::R(n) => result == 0 } } {
            match s { S::L(n) => n, S::R(n) => 0 } }
        fn h(a: &mut [B]) { }";
    // A specification can't make an array.
    let old = &old.replace("b: [A] }", "b: A }").replace("b: [a][0]", "b: a");
    let file = approve(old, &["f", "g", "h"]);
    // Everything in another order, so that every number is different.
    let new = "fn h(z: &mut [B]) { }
        fn other() { }
        fn g(s: S, t: (T, [A])) -> u64 ensures { match s { S::L(n) => result == n, S::R(n) => result == 0 } } {
            match s { S::L(n) => n, S::R(n) => 0 } }
        struct Only { a: B, b: A }
        fn f(a: A) -> B ensures { result.x == a.x } { B { x: a.x, y: 0 } }
        struct New { x: bool }
        enum T { L(u64), R(u64) }
        struct B { x: u64, y: u64 }
        enum S { L(u64), R(u64) }
        struct A { x: u64, y: u64 }";
    let (codes, text) = errors(&dir, new, &file);
    assert!(codes.is_empty(), "{text}");
    assert!(text.contains("not in old.contracts: other\n"), "{text}");
    for (from, to, message) in [
        ("fn f(a: A) -> B", "fn f(a: B) -> B", "this is `fn(B) -> B`, and not `fn(A) -> B`"),
        ("t: (T, [A])", "t: (S, [A])", "and not `fn(S, (T, [A])) -> u64`"),
        ("t: (T, [A])", "t: (T, [B])", "this is `fn(S, (T, [B])) -> u64`"),
        ("z: &mut [B]", "z: &mut [A]", "this is `fn(&mut [A]) -> ()`"),
        // Only a contract uses it.
        ("Only { a: B, b: A }", "Only { b: A, a: B }", "this is `struct Only { b: A, a: B }`"),
        ("Only { a: B, b: A }", "Only { a: A, b: B }", "this is `struct Only { a: A, b: B }`"),
        ("struct Only { a: B, b: A }", "", "the program has no type `Only`"),
        ("struct Only { a: B, b: A }", "enum Only { A(B, A) }", "this is `enum Only { A(B, A) }`"),
        ("enum T { L(u64), R(u64) }", "enum T { R(u64), L(u64) }", "this is `enum T { R(u64), L(u64) }`"),
    ] {
        assert_eq!(new.matches(from).count(), 1, "{from}");
        let (codes, text) = errors(&dir, &new.replace(from, to), &file);
        assert!(codes == ["approved-type"] && text.contains(message), "{from} {to}: {text}");
    }
    // Types are compared by what is printed, so no type may look like another one.
    for item in ["struct u64 { x: bool }", "enum bool { A, B }", "enum S { A } struct S { x: u64 }"] {
        assert_eq!(troth::compile(item).err().unwrap()[0].code, "duplicate-name", "{item}");
    }
    // The end of a long type, a result where there was none, and two `&mut` parameters that change places.
    let fields: String = (0..30).map(|i| format!("field{i}: u64, ")).collect();
    let old = format!(
        "struct Long {{ {fields}last: bool }} fn f(l: Long) {{ }} fn g() {{ }}
        fn h(a: &mut u64, b: &mut u64) ensures {{ final(a) == 1, final(b) == 2 }} {{ a = 1; b = 2; }}"
    );
    let file = approve(&old, &["f", "g", "h"]);
    for (from, to, codes) in [
        ("last: bool", "last: bool", &[][..]),
        ("last: bool", "last: u8", &["approved-type"]),
        ("fn g() { }", "fn g() -> u8 { 1 }", &["approved-type"]),
        ("fn h(a: &mut u64, b: &mut u64)", "fn h(b: &mut u64, a: &mut u64)", &["approved-ensures"]),
    ] {
        assert_eq!(errors(&dir, &old.replace(from, to), &file).0, codes, "{to}");
    }
    // The right function is called, although others have the same types.
    let old =
        "fn a(x: u64) -> u64 ensures { result == 1 } { 1 } fn b(x: u64) -> u64 ensures { result == 2 } { 2 }";
    let new =
        "fn b(x: u64) -> u64 ensures { result == 2 } { 2 } fn a(x: u64) -> u64 ensures { result == 1 } { 1 }";
    assert!(errors(&dir, new, &approve(old, &["a", "b"])).0.is_empty());
    let new =
        "fn b(x: u64) -> u64 ensures { result == 1 } { 1 } fn a(x: u64) -> u64 ensures { result == 2 } { 2 }";
    assert_eq!(errors(&dir, new, &approve(old, &["a", "b"])).0, ["approved-ensures"; 2]);
    // So is whether the right one returns.
    let old = "fn a(x: u64) { } fn b(x: u64) { while x < 1 { } }";
    let file = approve(old, &["a", "b"]);
    assert!(errors(&dir, "fn b(x: u64) { while x < 1 { } } fn a(x: u64) { }", &file).0.is_empty());
    let (codes, text) = errors(&dir, "fn b(x: u64) { } fn a(x: u64) { while x < 1 { } }", &file);
    assert!(codes == ["approved-partial"] && text.contains("`a` may never return"), "{text}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// Contracts that are kept don't help a program that isn't verified, and each function has its own status in both lists.
#[test]
fn the_program_has_to_verify_too() {
    let dir = scratch("alone");
    let file = "fn f(x: u64) -> u64 ensures { result == 1 };";
    std::fs::write(dir.join("old.contracts"), file).unwrap();
    // `bad` can overflow. The second `f` doesn't meet its own contract, from which the approved one follows.
    for (body, own, kept) in [("1", "proved", "proved"), ("2", "unproved", "conditional")] {
        let new = format!(
            "fn bad(x: u64) -> u64 {{ x + 1 }} fn f(x: u64) -> u64 ensures {{ result == 1 }} {{ {body} }}"
        );
        std::fs::write(dir.join("new.troth"), new).unwrap();
        let args = ["prove", "new.troth", "--approved", "old.contracts", "--evidence", "ev"];
        let (code, text, _) = troth(&dir, &args);
        assert_eq!(code, 1, "{text}");
        assert!(text.contains("NOT verified") && !dir.join("ev").join("manifest.json").exists(), "{text}");
        let table: Vec<_> = text.lines().filter(|l| l.contains("obligations")).collect();
        let status = |l: &str| l.split_whitespace().take(2).collect::<Vec<_>>().join(" ");
        let table: Vec<String> = table.into_iter().map(status).collect();
        assert_eq!(table[..3], ["bad unproved".into(), format!("f {own}"), format!("f {kept}")], "{text}");
        let (code, json, _) = troth(&dir, &[&args[..], &["--json"]].concat());
        let (program, approved) = json.split_once("\"approved\":").unwrap();
        let has = |part: &str, status| part.contains(&format!("\"name\":\"f\",\"status\":\"{status}\""));
        assert!(code == 1 && has(program, own) && has(approved, kept), "{json}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// The errors point into the approved file, to the clause that they are about.
#[test]
fn messages_point_to_the_clause() {
    let dir = scratch("clauses");
    let old = "struct P { x: u64, y: u64 }
        fn f(a: &mut [P], b: [P], i: u64)
            requires { a.len() > 0, b.len() > 0,
                i < 1 }
            ensures {
                final(a).len() == old(a).len() && b.len() > 0,
                true,
                final(a)[0].x == 1 && final(a)[0].y == 2,
                forall k in 1..old(a).len(): final(a)[k] == old(a)[k],
                i == 0 }
        { a[0] = P { x: 1, y: 2 }; }
        fn g() -> u64 ensures { result == 3 } { 3 }";
    // Lines of comments, so that no position is one of the program.
    let file = format!("{}{}", "// A line that isn't in the program\n".repeat(40), approve(old, &["f", "g"]));
    let at = |clause: &str| {
        let before = file.split_once(clause).unwrap().0;
        let line = before.matches('\n').count() + 1;
        format!("old.contracts:{line}:{}: error", before.len() - before.rfind('\n').unwrap())
    };
    for (from, to, code, clauses) in [
        ("final(a).len() == old(a).len() && b.len() > 0,", "final(a).len() == old(a).len(),", "", &[][..]),
        ("final(a)[0].x == 1 && ", "", "approved-ensures", &["final(a)[0].x == 1"]),
        ("== old(a)[k],", "== old(a)[k] || k == 7,", "approved-ensures", &["forall k"]),
        ("i == 0 }", "true }", "", &[]),
        ("ensures { result == 3 }", "ensures { result > 2 }", "approved-ensures", &["result == 3"]),
        (
            "ensures { result == 3 }",
            "requires { false } ensures { result == 3 }",
            "approved-requires",
            &["g()"],
        ),
        ("i < 1 }", "i < 1, b[0].x == 0 }", "approved-requires", &["a.len() > 0, b"]),
        (
            "&& final(a)[0].y == 2,\n                forall k",
            ",\n                forall k",
            "approved-ensures",
            &["final(a)[0].x"],
        ),
    ] {
        assert_eq!(old.matches(from).count(), 1, "{from}");
        let (codes, text) = errors(&dir, &old.replace(from, to), &file);
        assert_eq!(codes, vec![code; clauses.len()], "{to}: {text}");
        clauses.iter().for_each(|c| assert!(text.contains(&at(c)), "{to}: no {} in {text}", at(c)));
        if !clauses.is_empty() {
            assert!(text.contains("can't show that") && !text.contains("weaker"), "{text}");
            let json = troth(&dir, &["prove", "new.troth", "--approved", "old.contracts", "--json"]).1;
            let line = at(clauses[0]).split(':').nth(1).unwrap().to_string();
            assert!(json.contains(&format!("\"kind\":\"{code}\",\"line\":{line},")), "{json}");
        }
    }
    // Two clauses at once, and what the message says.
    let both = old
        .replace("== old(a)[k],", "== old(a)[k] || true,")
        .replace("final(a)[0].y == 2", "final(a)[0].y > 1");
    let (codes, text) = errors(&dir, &both, &file);
    assert!(
        codes.len() >= 2 && text.contains(&at("forall k")) && text.contains(&at("final(a)[0].x == 1")),
        "{text}"
    );
    assert!(text.contains("to prove: final(a)[0].y == 2\n"), "{text}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// For every function, `clauses` finds out where its obligations come from by counting. This has to add up.
#[test]
fn every_obligation_has_a_clause() {
    let checker = Checker::find().unwrap();
    for (path, src) in programs(&["examples", "examples/loops"]) {
        let c = troth::compile(&src).unwrap();
        let names: Vec<&str> = c.program.fns.iter().map(|f| f.name.as_str()).collect();
        let file = contracts(&src, &c, &names);
        let mut approved = Approved::new("", &file, &c).unwrap_or_else(|d| panic!("{path}: {d:?}"));
        let first = c.tree.len();
        // As if all of them had failed.
        let obs = checker.obligations(&approved.tree).unwrap();
        let checked = |ob| troth::verify::Checked {
            ob,
            id: String::new(),
            verdict: troth::checker::Verdict::Missing,
            reason: None,
        };
        let mut report = troth::verify::Report {
            obs: obs.into_iter().map(checked).collect(),
            status: vec![],
            accepted: false,
            certs: vec![],
            reused: 0,
        };
        approved.locate(&mut report, &checker);
        for (i, name) in names.iter().enumerate() {
            let own = report.obs.iter().filter(|c| c.ob.func as usize == first + i);
            let spans: Vec<_> = own
                .filter(|c| c.ob.kind == "postcondition")
                .map(|c| approved.compiled.spans[c.ob.label as usize])
                .collect();
            assert!(spans.is_sorted_by_key(|s| s.start), "{path}: {name}");
            for clause in &approved.compiled.program.fns[i].ensures {
                assert!(
                    spans.contains(&clause.span),
                    "{path}: {name}: {}",
                    &file[clause.span.start..clause.span.end]
                );
            }
        }
    }
}

#[test]
fn approved_files_that_are_wrong() {
    let dir = scratch("wrong");
    let program = "struct P { x: u64 } fn f(p: P) -> u64 ensures { result == p.x } { p.x } fn partial(partial: u64) { }";
    let types = "struct P { x: u64 }";
    for (file, code) in [
        ("", "approved-empty"),
        ("// fn f();", "approved-empty"),
        ("struct P { x: u64 } spec fn f() -> bool { true }", "approved-empty"),
        ("fn", "syntax"),
        ("fn f(p: P) -> u64", "syntax"),
        ("struct P { x: u64 } fn f(p: P) -> u64 { p.x }", "syntax"),
        ("struct P { x: u64 } fn f(p: P) -> u64 ensures { result == p.x } { p.x };", "syntax"),
        ("struct P { x: u64 } fn f(p: P) -> u64; fn f(p: P) -> u64;", "duplicate-name"),
        ("struct P { x: u64 } fn f(p: P) -> u64 decreases 1;", "syntax"),
        ("struct P { x: u64 } partial f(p: P) -> u64;", "syntax"),
        ("partial struct P { x: u64 } fn f(p: P) -> u64;", "syntax"),
        ("struct P { x: u64 } partial partial fn f(p: P) -> u64;", "syntax"),
        ("partial spec fn g() -> bool { true } fn f();", "syntax"),
        // What the program knows doesn't count.
        ("fn f(p: P) -> u64;", "undefined-type"),
        ("struct P { x: u64 } fn f(p: P) -> u64 ensures { ok(p) };", "undefined-function"),
        ("struct P { x: u64 } fn f(p: P) -> u64 ensures { result == MAX };", "undefined-name"),
        ("struct P { x: u64 } fn f(p: P) -> u64 ensures { result };", "type-mismatch"),
        // A program is no approved file.
        (program, "syntax"),
    ] {
        let more = format!("{program} spec fn ok(p: P) -> bool {{ true }} const MAX: u64 = 1;");
        let (codes, text) = errors(&dir, &more, file);
        assert!(codes == [code] && text.starts_with("old.contracts:"), "{file}: {text}");
        let json = troth(&dir, &["prove", "new.troth", "--json", "--approved", "old.contracts"]).1;
        let start = "{\"status\":\"rejected\",\"file\":\"old.contracts\",\"diagnostics\":[{";
        assert!(json.starts_with(start), "{json}");
    }
    // Contracts that no program could prove: an index that might be out of bounds.
    let one = "fn f(a: [u8]) -> u64 ensures { result == 1 } { 1 }";
    for (file, code) in [
        ("fn f(a: [u8]) -> u64 requires { a[0] == 0 };", "bounds"),
        ("fn f(a: [u8]) -> u64 requires { a.len() > 0, a[0] == 0 };", ""),
        ("fn f(a: [u8]) -> u64 ensures { a[0] == a[0] };", "approved-ensures"),
    ] {
        let (codes, text) = errors(&dir, one, file);
        assert_eq!(codes.first().map_or("", String::as_str), code, "{file}: {text}");
    }
    // `partial` is a name like any other in a program, and in an approved file too.
    let file = format!("{types} partial fn partial(partial: u64); fn f(p: P) -> u64;");
    let (codes, text) = errors(&dir, program, &file);
    assert!(codes.is_empty(), "{text}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// The language is the same as before.
#[test]
fn programs_need_bodies() {
    for (src, message) in [
        ("fn f();", "expected `{`, found `;`"),
        ("fn f() requires { true } ensures { true };", "expected `{`, found `;`"),
        ("fn f() decreases 1;", "expected `{`, found `;`"),
        ("partial fn f() { }", "expected `fn`, `spec fn`, `struct`, `enum` or `const`, found `partial`"),
    ] {
        let diags = troth::compile(src).err().expect(src);
        assert_eq!((diags[0].code, diags[0].message.as_str()), ("syntax", message), "{src}");
    }
}

/// The functions that only the checker gets don't turn up anywhere else, and no program can call them or have their names.
#[test]
fn added_functions_are_invisible() {
    let dir = scratch("names");
    // Names that somebody could take for generated ones. Nothing satisfies the second contract, and no sample the third.
    let src = "fn f(x: u64) -> u64 ensures { result == x } { x }
        fn f_approved(x: u64) requires { x > 1, x < 1 } { }
        fn approved(x: u64) -> u64 requires { x * x == 12321 } ensures { result == x } { f(x) }
        fn f1() -> u64 ensures { result == 2 } { 2 }";
    let file = approve(src, &["f", "f_approved", "approved", "f1"]);
    let (codes, text) = errors(&dir, src, &file);
    assert!(codes.is_empty() && !text.contains('\''), "{text}");
    assert_eq!(text.matches("warning").count(), 2, "{text}");
    assert_eq!(text.matches("samples satisfy `requires`").count(), 4, "{text}");
    let [plain, json] = [&[][..], &["--approved", "old.contracts"]]
        .map(|more| troth(&dir, &[&["prove", "new.troth", "--json"], more].concat()).1);
    let plain = plain.strip_suffix("}\n").unwrap();
    let more = json.strip_prefix(plain).expect("the same, and something after it");
    assert!(
        more.starts_with(",\"approved\":{\"file\":\"old.contracts\",") && more.contains("\"not_in_file\":[]"),
        "{more}"
    );
    assert!(!json.contains('\''), "{json}");
    for call in ["f'(1)", "f '(1)"] {
        let codes = troth::compile(&format!("{src} fn g() {{ {call}; }}")).err().unwrap();
        assert_eq!(codes[0].code, "unexpected-character");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn command_line() {
    let dir = scratch("options");
    std::fs::write(dir.join("a"), format!("{ACCOUNT} fn main() {{ }} fn start() -> u8 {{ 0 }} fn step(s: u8, i: [u8]) -> (u8, [u8]) {{ (s, i) }}")).unwrap();
    std::fs::write(dir.join("c"), approve(ACCOUNT, &ALL)).unwrap();
    std::fs::write(dir.join("bad"), "fn missing();").unwrap();
    let options = [&["--json"][..], &["--approved", "c"], &["--evidence", "ev"]];
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        for n in 0..=3 {
            let args: Vec<&str> = order[..n].iter().flat_map(|&i| options[i]).copied().collect();
            let (code, out, _) = troth(&dir, &[&["prove", "a"], &args[..]].concat());
            let used = |option: &str| args.contains(&option);
            assert_eq!(code, 0, "{args:?}");
            assert_eq!(out.starts_with("{\"schema\""), used("--json"), "{args:?}");
            assert_eq!(
                out.contains(&sha256::hex(&std::fs::read(dir.join("c")).unwrap())),
                used("--approved"),
                "{args:?}"
            );
            assert_eq!(dir.join("ev").exists(), used("--evidence"), "{args:?}");
            let _ = std::fs::remove_dir_all(dir.join("ev"));
        }
    }
    assert_eq!(troth(&dir, &["prove", "a", "--evidence", "ev"]).0, 0);
    // An option that isn't understood is never ignored.
    for args in [
        &["prove", "a", "--approved"][..],
        &["prove", "a", "c"],
        &["prove", "a", "--aproved", "c"],
        &["prove", "--approved", "c", "a"],
        &["prove", "a", "--approved", "c", "--approved", "bad"],
        &["prove", "a", "--approved", "bad", "--approved", "c"],
        &["prove", "a", "--json", "--json"],
        &["prove", "a", "--evidence", "--approved", "c"],
        &["prove", "a", "--evidence", "--approved"],
        &["prove", "a", "--approved", "--json"],
        &["prove", "a", "--evidence", "ev", "--approved", "missing"],
        &["prove", "a", "--evidence", "ev", "--approved", "."],
        &["check", "a", "--approved", "c"],
        &["check", "a", "--approved"],
        &["tree", "a", "--approved", "c"],
        &["core", "a", "--approved", "c"],
        &["run", "a", "--approved", "c"],
        &["run", "a", "main", "--approved", "c"],
        &["mutate", "a", "--approved", "c"],
        &["serve", "a", "--approved", "c"],
        &["serve", "a", "--partial", "--approved", "c"],
        &["build", "a", "--approved"],
        &["build", "a", "b", "--approved", "c"],
        &["contracts", "a", "--approved", "c"],
        &["contracts", "a"],
        &["contracts", "a", "missing"],
        &["contracts", "a", "deposit", "ok"],
        &["contracts", "a", "Acc"],
        &["contracts", "missing", "deposit"],
        &["--approved", "c"],
    ] {
        let (code, out, err) = troth(&dir, args);
        let failed = if args.contains(&"--json") { "{\"status\":\"failed\"," } else { "" };
        let quiet = out.is_empty() == failed.is_empty() && out.starts_with(failed);
        assert!(
            code == 2 && quiet && !err.is_empty() && !err.contains("panicked"),
            "{args:?}: {code} {out} {err}"
        );
    }
    // A mistyped name doesn't cost the evidence, and no program was built.
    assert_eq!(std::fs::read_dir(dir.join("ev")).unwrap().count(), 3);
    assert_eq!(std::fs::read_dir(&dir).unwrap().count(), 4);
    let name = "x\na: verified, trothck accepted 9 of 9 obligations";
    let (code, _, err) = troth(&dir, &["prove", "a", "--approved", name]);
    assert!(code == 2 && !err.contains("\na: "), "{err}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// The evidence is about the program that `trothck` checked, and the manifest says what isn't in it.
#[test]
fn evidence_names_the_approved_file() {
    let dir = scratch("evidence");
    let file = approve(ACCOUNT, &["deposit", "count"]).replace("fn count", "partial fn count");
    let (codes, text) = errors(&dir, ACCOUNT, &file);
    assert!(codes.is_empty(), "{text}");
    let hash = sha256::hex(file.as_bytes());
    assert!(text.contains(&format!("the contracts in old.contracts, SHA-256 {hash}:\n")), "{text}");
    assert!(text.contains("not in old.contracts: sum, twice, fee\n"), "{text}");
    let read = |name: &str| std::fs::read_to_string(dir.join("ev").join(name)).unwrap();
    let (tree, manifest) = (read("program.tree"), read("manifest.json"));
    for part in [
        format!(
            "\"approved\":{{\"file\":\"old.contracts\",\"sha256\":\"{hash}\",\"who_wrote_it\":\"Unknown\""
        ),
        "{\"function\":\"deposit\",\"added\":\"deposit'\",\"has_to_return\":true}".into(),
        "{\"function\":\"count\",\"added\":\"count'\",\"has_to_return\":false}".into(),
        "\"not_in_file\":[\"sum\",\"twice\",\"fee\"]".into(),
        "\"only_checked_by_the_front_end\":[\"that each function of the file is in the program\"".into(),
        format!("\"tree_sha256\":\"{}\"", sha256::hex(tree.as_bytes())),
    ] {
        assert!(manifest.contains(&part), "{part} in {manifest}");
    }
    // Everything of the program comes first, as without the approved file.
    let plain = troth(&dir, &["tree", "new.troth"]).1;
    let added = tree.strip_prefix(plain.strip_suffix(")\n").unwrap()).expect("the program itself");
    assert_eq!(added.matches("(fn ").count(), 2);
    assert!(added.contains("(fn deposit'") && added.contains("(fn count'"), "{added}");
    assert_eq!(added.matches("(dec ").count(), 1);
    // `trothck` alone comes to the same verdict, and to another one about another contract.
    let check = |tree: &str| {
        std::fs::write(dir.join("tree"), tree).unwrap();
        let mut command = Command::new(Checker::find().unwrap().path);
        command.arg("check").arg(dir.join("tree")).arg(dir.join("ev/program.certs"));
        command.output().unwrap().status.code().unwrap()
    };
    assert_eq!(check(&tree), 0);
    let requires = plain.split("(req ").nth(1).unwrap().lines().next().unwrap();
    assert_eq!(check(&tree.replacen(&format!("(req {requires}"), "(req 0)", 1)), 1);
    // Without the approved file, the manifest doesn't mention one.
    assert_eq!(troth(&dir, &["prove", "new.troth", "--evidence", "ev"]).0, 0);
    assert!(!read("manifest.json").contains("approved") && read("program.tree") == plain);
    std::fs::remove_dir_all(dir).unwrap();
}

/// Without the check for a lost measure, `trothck` would still notice it, because the added function claims to return.
#[test]
fn added_functions_return_too() {
    let c = troth::compile(ACCOUNT).unwrap();
    let file = contracts(ACCOUNT, &c, &ALL);
    let approved = Approved::new("", &file, &c).unwrap_or_else(|d| panic!("{d:?}"));
    let checker = Checker::find().unwrap();
    let accepted = |tree: &_| troth::verify::prove(tree, &checker, &Default::default()).unwrap().accepted;
    assert!(accepted(&approved.tree));
    let mut tree = approved.tree;
    let count = c.program.fns.iter().position(|f| f.name == "count").unwrap();
    let twice = c.program.fns.iter().position(|f| f.name == "twice").unwrap();
    tree[count].dec = None;
    tree[twice].dec = None;
    assert!(!accepted(&tree));
}

fn programs(dirs: &[&str]) -> Vec<(String, String)> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let files = dirs.iter().flat_map(|dir| std::fs::read_dir(root.join(dir)).unwrap());
    let mut paths: Vec<PathBuf> = files.map(|entry| entry.unwrap().path()).collect();
    paths.retain(|p| p.extension().is_some_and(|e| e == "troth"));
    paths.sort();
    paths.into_iter().map(|p| (p.display().to_string(), std::fs::read_to_string(p).unwrap())).collect()
}

/// `proofs.rs` does the same with the matching engine and the programs in `frontend/`, which take longer.
#[test]
fn every_example_keeps_its_own_contracts() {
    let dir = scratch("trip");
    for (path, src) in programs(&["examples", "examples/loops"]) {
        if path.ends_with("matching.troth") {
            continue;
        }
        let c = troth::compile(&src).unwrap();
        let names: Vec<&str> = c.program.fns.iter().map(|f| f.name.as_str()).collect();
        let (code, file, err) = troth(&dir, &[&["contracts", &path], &names[..]].concat());
        assert_eq!((code, err.as_str()), (0, ""), "{path}");
        std::fs::write(dir.join("all"), &file).unwrap();
        let (code, out, err) = troth(&dir, &["prove", &path, "--approved", "all"]);
        assert_eq!(code, 0, "{path}: {out}{err}");
        assert!(!out.contains("not in all"), "{path}: {out}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}

/// What is printed for one function is complete, and has nothing that the function doesn't need.
#[test]
fn contracts_have_what_they_need() {
    for (path, src) in programs(&["examples", "examples/loops", "frontend", "tests/run"]) {
        let c = troth::compile(&src).unwrap();
        for (i, f) in c.program.fns.iter().enumerate() {
            let file = contracts(&src, &c, &[&f.name]);
            let approved =
                Approved::new("", &file, &c).unwrap_or_else(|d| panic!("{path}: {}: {d:?}", f.name));
            assert_eq!(approved.compiled.tree.len(), 1);
            let added = approved.tree.last().unwrap();
            // The same contract.
            assert_eq!((&added.req, &added.ens), (&c.tree[i].req, &c.tree[i].ens), "{path}: {}", f.name);
            assert_eq!(added.dec.is_some(), c.is_total(i));
            assert_eq!(file.contains("partial fn"), !c.is_total(i));
        }
    }
    let count = "fn count(n: u64) -> u64\n    ensures { result == n };\n";
    assert_eq!(approve(ACCOUNT, &["count"]), count);
    let deposit = approve(ACCOUNT, &["deposit"]);
    for part in ["const MAX", "struct Limits", "struct Acc", "spec fn below", "spec fn ok"] {
        assert!(deposit.contains(part), "{part} in {deposit}");
    }
    for part in ["empty", "Fee", "///", "count", "{\n    if"] {
        assert!(!deposit.contains(part), "{part} in {deposit}");
    }
    // In the order of the program, and each once.
    assert_eq!(approve(ACCOUNT, &["count", "deposit", "count"]), format!("{deposit}{count}"));
}
