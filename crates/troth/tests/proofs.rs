//! What `prove` accepts, and what it must not.

use troth::approved::{Approved, contracts};
use troth::cache::Cache;
use troth::checker::Checker;
use troth::verify::{Report, prove, prove_again};

fn verify(src: &str) -> (Report, bool) {
    let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}\n{src}"));
    let report = prove(&c.tree, &Checker::find().unwrap(), &Default::default()).unwrap();
    (report, (0..c.tree.len()).all(|i| c.is_total(i)))
}

/// Accepts the example, also with its own contracts as approved ones, and rejects it after each replacement, although the certificates of the
/// right one are at hand.
fn example(name: &str, wrong: &[(&str, &str)]) {
    let path = format!("{}/../../examples/{name}.troth", env!("CARGO_MANIFEST_DIR"));
    let src = std::fs::read_to_string(path).unwrap();
    let c = troth::compile(&src).unwrap_or_else(|d| panic!("{name}: {d:?}"));
    assert!((0..c.tree.len()).all(|i| c.is_total(i)), "{name}");
    let functions: Vec<&str> = c.program.fns.iter().map(|f| f.name.as_str()).collect();
    let file = contracts(&src, &c, &functions);
    let tree = Approved::new("", &file, &c).unwrap_or_else(|d| panic!("{name}: {d:?}")).tree;
    // All functions of the program, and one more for each of them.
    assert_eq!((&tree[..c.tree.len()], tree.len()), (&c.tree[..], 2 * c.tree.len()));
    let mut cache = Cache::default();
    let mut accepts = |tree: &_| {
        prove_again(tree, &Checker::find().unwrap(), &Default::default(), &mut cache).unwrap().accepted
    };
    assert!(accepts(&tree), "{name}");
    for (from, to) in wrong {
        assert_eq!(src.matches(from).count(), 1, "{name}: {from}");
        let changed = src.replace(from, to);
        assert_ne!(changed, src);
        let c = troth::compile(&changed).unwrap_or_else(|d| panic!("{d:?}\n{changed}"));
        assert!(!accepts(&c.tree), "{name} is accepted with `{to}`");
    }
}

#[test]
fn binary_search() {
    let absent = "result == a.len() ==> forall k in 0..a.len(): a[k] != target";
    let wrong_contract = (absent, "result == a.len() ==> forall k in 0..a.len(): a[k] < target");
    let skips_an_element = ("else { hi = mid; }", "else { hi = mid - 1; }");
    let runs_forever = ("{ lo = mid + 1; }", "{ lo = mid; }");
    example("binary_search", &[wrong_contract, skips_an_element, runs_forever]);
}

#[test]
fn matching() {
    let last_come_first_served = (
        "s.orders[p - 1].key >= x.key\n        invariant { p <= n, forall k in p..n: s.orders[k].key >= x.key }",
        "s.orders[p - 1].key > x.key\n        invariant { p <= n, forall k in p..n: s.orders[k].key > x.key }",
    );
    let stops_too_early = ("if o.key + key < 0 { return; }", "if o.key + key <= 0 { return; }");
    let loses_the_rest = ("    s.orders[s.len - 1].qty = o.qty - left;\n", "    s.len = s.len - 1;\n");
    let refuses_everybody = ("if own.len == PLACES {", "if own.len <= PLACES {");
    let cancels_nothing = ("let p = find(b.sell, id);", "let p = b.sell.len;");
    example(
        "loops/matching",
        &[last_come_first_served, stops_too_early, loses_the_rest, refuses_everybody, cancels_nothing],
    );
}

/// The contracts of `order` and `cancel` in the matching engine allow only one result, so no wrong engine meets them.
#[test]
fn matching_has_one_result() {
    let read =
        |path: &str| std::fs::read_to_string(format!("{}/../../{path}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let engine = read("examples/loops/matching.troth");
    let engine = engine.split("// From here on").next().unwrap();
    let both = format!("{engine}\n{}", read("research/reviews/matching/unique.troth"));
    let (report, total) = verify(&both);
    assert!(report.accepted && total);
    // A contract that says less allows more.
    for (from, to) in [
        ("(t.left[t.count] > 0 ==> nobody_agrees(other, key))", "true"),
        (
            "Rest::Refused => t.left[t.count] > 0 && own == own_before && own.len == PLACES",
            "Rest::Refused => t.left[t.count] > 0 && own == own_before",
        ),
    ] {
        assert_eq!(both.matches(from).count(), 1, "{from}");
        assert!(!verify(&both.replace(from, to)).0.accepted, "{to}");
    }
}

/// The matching engine takes a line for an order exactly if it has the form of one.
#[test]
fn matching_reads_what_a_line_says() {
    let engine = "examples/loops/matching.troth";
    proves(&[engine, "research/models/sums/what_a_line_says.troth"]);
    // It is about the engine, so alone it says nothing.
    let (code, _) = troth_prove(&["research/models/sums/what_a_line_says.troth"]);
    assert_eq!(code, Some(1));
}

/// `troth prove` with these files, from the top folder.
fn troth_prove(files: &[&str]) -> (Option<i32>, String) {
    let mut troth = std::process::Command::new(env!("CARGO_BIN_EXE_troth"));
    troth.arg("prove").args(files).current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."));
    let out = troth.output().unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap())
}

/// The files verify as one program, and every function returns.
fn proves(files: &[&str]) {
    let (code, out) = troth_prove(files);
    assert!(code == Some(0) && files.iter().all(|f| out.contains(&format!("\nfile {f}\n"))), "{out}");
    assert!(out.contains("  total  ") && !out.contains("  partial  "), "{out}");
}

/// "Accepted exactly if", in the way of examples/json, for a tiny grammar. If the rule allows `[1,]` too, the same parser doesn't accept all of it.
#[test]
fn brackets() {
    let src = include_str!("../../../research/models/json/brackets.troth");
    let (report, total) = verify(src);
    assert!(report.accepted && total);
    let rule = "if a == b',' { is_value(b) }";
    assert_eq!(src.matches(rule).count(), 1);
    assert!(!verify(&src.replace(rule, "if a == b',' { is_value(b) || b == b']' }")).0.accepted);
}

/// What examples/json says about its output allows only one text for the same tokens, and tells the three answers apart. If it says less, that isn't
/// proved, and nothing else would notice.
#[test]
fn json_is_written_in_one_way() {
    proves(&["examples/json/grammar.troth", "research/models/json/one_text.troth"]);
    let grammar = include_str!("../../../examples/json/grammar.troth");
    let one_text = include_str!("../../../research/models/json/one_text.troth");
    for (part, less) in [
        (" && out[at[j.count]] == b'\\n'\n", "\n"),
        ("out.len() == at[j.count] + 1 && ", "out.len() > at[j.count] && "),
        ("at[i + 1] == at[i] + (j.tokens[i].to", "at[i + 1] >= at[i] + (j.tokens[i].to"),
        ("fn is_refusal(out: [u8]) -> bool {\n", "fn is_refusal(out: [u8]) -> bool {\n true || "),
        ("fn is_too_long(out: [u8]) -> bool {\n", "fn is_too_long(out: [u8]) -> bool {\n true || "),
    ] {
        assert_eq!(grammar.matches(part).count(), 1, "{part}");
        assert!(!verify(&(grammar.replace(part, less) + one_text)).0.accepted, "{part}");
    }
}

/// The contract of `write` in the matching engine allows only one text.
#[test]
fn matching_writes_one_text() {
    proves(&["examples/loops/matching.troth", "research/models/sums/one_text.troth"]);
    let engine = include_str!("../../../examples/loops/matching.troth");
    let one_text = include_str!("../../../research/models/sums/one_text.troth");
    // Without the clause against zeros in front, a number has many texts.
    let part = |text: &str, from: &str, to: &str| {
        text.split_once(from).and_then(|t| t.1.split_once(to)).expect("has both").0.to_string()
    };
    let numbers = part(engine, "// Text to write\n", "/// From `from` to `to` is the line `E`.")
        + one_text.split("fn one_line(").next().unwrap();
    let zeros = "\n        && (from + 2 < to ==> o.bytes[from + 1] != b'0')";
    holds_and_fails("", &[(&numbers.replace(zeros, "HERE"), zeros, "")]);
}

#[test]
fn bounded() {
    let rounds_up = ("result == (a + b) / 2", "result == (a + b + 1) / 2");
    let returns_the_smaller = ("if a > b { a } else { b }", "if a > b { b } else { a }");
    let overflows = ("if a <= 255 - b", "if a <= 255");
    example("bounded", &[rounds_up, returns_the_smaller, overflows]);
}

#[test]
fn ledger() {
    let wrong_contract =
        ("result[to] == old(balances)[to] + amount", "result[to] == old(balances)[to] - amount");
    let wrong_balance = ("balances[to] = moved.to;", "balances[to] = moved.from;");
    let forgets_one = ("balances[from] = moved.from;", "");
    example("ledger", &[wrong_contract, wrong_balance, forgets_one]);
}

#[test]
fn array_ops() {
    let wrong_contract = ("forall k in 0..a.len(): a[k] <= result", "forall k in 0..a.len(): a[k] < result");
    let finds_the_smallest = ("if a[i] > a[best]", "if a[i] < a[best]");
    let swaps_too_little = ("    y = t;\n", "");
    let swaps_an_element_with_itself =
        ("if i != j { exchange(&mut a[i], &mut a[j]); }", "exchange(&mut a[i], &mut a[j]);");
    let wrong = [wrong_contract, finds_the_smallest, swaps_too_little, swaps_an_element_with_itself];
    example("array_ops", &wrong);
}

#[test]
fn ring_buffer() {
    let wrong_contract = ("at(result.0, i) == at(old(r), i + 1)", "at(result.0, i) == at(old(r), i)");
    let does_not_wrap = ("else { r.len - room }", "else { r.len }");
    let loses_the_length = ("    r.len = r.len + 1;\n", "");
    example("ring_buffer", &[wrong_contract, does_not_wrap, loses_the_length]);
}

#[test]
fn sort() {
    let strictly = ("j in i..hi: a[i] <= a[j]", "j in i..hi: a[i] < a[j]");
    let sorts_downwards = ("if a[j] < a[m]", "if a[j] > a[m]");
    let swaps_too_little = ("        a[i] = a[m];\n", "");
    let stops_early = ("while j < n\n", "while j + 1 < n\n");
    // The result is still sorted.
    let loses_an_element = ("        a[m] = t;\n", "");
    example("sort", &[strictly, sorts_downwards, swaps_too_little, stops_early, loses_an_element]);
}

#[test]
fn merge_sort() {
    let takes_the_larger = ("b[i] <= b[j]) {", "b[i] >= b[j]) {");
    let halves_overlap = ("sort_part(&mut a, mid, hi);", "sort_part(&mut a, lo, hi);");
    // The result is still sorted.
    let takes_one_twice = ("            i = i + 1;\n", "");
    let forgets_where_from = ("            from[k] = j;\n", "");
    let twice_is_allowed = ("            forall x in lo..k: forall y in lo..x: from[y] != from[x],\n", "");
    let wrong = [takes_the_larger, halves_overlap, takes_one_twice, forgets_where_from, twice_is_allowed];
    example("merge_sort", &wrong);
}

/// `frontend.rs` compares it with the one in Rust, so two wrong ones are enough here. Each takes seconds.
#[test]
fn lexer() {
    let wrong_contract = (
        "if result.error == 0 { result.upto == src.len() } else { is_wrong(src, result.error, result.at) }",
        "result.upto == src.len()",
    );
    let loses_a_token = ("        t.count = t.count + 1;\n", "");
    example("../frontend/lexer", &[wrong_contract, loses_a_token]);
}

/// Half a minute, so what else is wrong is tried in `research/reviews/frontend/planted.py`.
#[test]
fn parser() {
    let skips_a_check = ("    if kind[m] != ELSE { return false; }\n", "");
    example("../frontend/parser", &[skips_a_check]);
}

#[test]
fn products() {
    let squares = "fn squares(n: u16) -> [i64]
        ensures { result.len() == n, forall j in 0..n: result[j] == j * j }
    {
        let mut a = [0; n];
        let mut i: u16 = 0;
        while i < n
            invariant { i <= n, a.len() == n, forall j in 0..i: a[j] == j * j }
            decreases n - i
        {
            a[i] = i as i64 * i as i64;
            i = i + 1;
        }
        a
    }";
    let cell = "fn cell(a: [i64], rows: u16, cols: u16, r: u16, c: u16) -> i64
        requires { r < rows, c < cols, a.len() == rows * cols }
    { a[r as u32 * cols as u32 + c as u32] }";
    for (src, from, to) in [
        (squares, "a[i] = i as i64 * i as i64;", "a[i] = i as i64 + i as i64;"),
        (cell, "c < cols", "c <= cols"),
        (cell, "r as u32 * cols as u32", "r as u32 * rows as u32"),
    ] {
        assert!(verify(src).0.accepted, "{src}");
        assert_eq!(src.matches(from).count(), 1, "{from}");
        assert!(!verify(&src.replace(from, to)).0.accepted, "{to}");
    }
}

#[test]
fn prefix_sums() {
    let wrong_contract = ("&& sums[0] == 0\n", "&& sums[0] == 1\n");
    let shifted = ("sums[i + 1] = sums[i] + a[i] as u64;", "sums[i] = sums[i] + a[i] as u64;");
    let too_short = ("[0; a.len() + 1]", "[0; a.len()]");
    let may_overflow = ("a.len() <= 4294967296", "a.len() <= 42949672960");
    example("prefix_sums", &[wrong_contract, shifted, too_short, may_overflow]);
}

#[test]
fn orders() {
    let wrong_contract =
        ("Order::Paid(price, paid) => price <= paid", "Order::Paid(price, paid) => price < paid");
    let keeps_the_change = ("(Order::Sent(price), paid - price)", "(Order::Sent(price), 0)");
    let sends_for_another_price = ("(Order::Sent(price), paid - price)", "(Order::Sent(paid), 0)");
    let revives = (
        "Event::Pay(amount) => (o, amount), _ => (o, 0) }",
        "Event::Pay(amount) => (Order::Open(amount), amount), _ => (o, 0) }",
    );
    let last_instead = ("if a[i] < a[k]", "if a[i] <= a[k]");
    example("orders", &[wrong_contract, keeps_the_change, sends_for_another_price, revives, last_instead]);
}

#[test]
fn buffer() {
    let wrong_contract = ("final(b).len == old(b).len + result,", "final(b).len == result,");
    let forgets_the_length = ("    b.len = b.len + 1;\n", "");
    let overwrites = ("b.bytes[b.len] = x;", "b.bytes[0] = x;");
    let changes_a_full_one = ("{ return false; }", "{ b.len = 0; return false; }");
    let ignores_a_full_one = ("if !push(&mut b, from[i]) { return i; }", "push(&mut b, from[i]);");
    example(
        "buffer",
        &[wrong_contract, forgets_the_length, overwrites, changes_a_full_one, ignores_a_full_one],
    );
}

/// What is known about a `&mut` parameter and its argument. Each program holds with the first claim, and not with the
/// second.
#[test]
fn mutable_parameters() {
    let functions = "struct S { x: i64, y: i64 }
        fn inc(x: &mut i64) requires { x < 100 } ensures { final(x) == old(x) + 1 } { x = x + 1; }
        fn swap(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) }
            { let t = x; x = y; y = t; }
        fn silent(x: &mut i64) { }";
    let cases = [
        (
            "fn f(x: &mut i64) requires { x < 100 } ensures { CLAIM } { x = x + 1; }",
            "final(x) == old(x) + 1",
            "final(x) == old(x)",
        ),
        (
            "fn f(x: &mut i64, y: &mut i64) ensures { CLAIM } { let t = x; x = y; y = t; }",
            "final(x) == old(y) && final(y) == old(x)",
            "final(x) == old(x)",
        ),
        // By value and `&mut` between each other.
        (
            "fn f(x: &mut i64, n: i64, y: &mut i64) ensures { CLAIM } { x = n; y = 2; }",
            "final(x) == n && final(y) == 2",
            "final(y) == n",
        ),
        (
            "fn f(x: &mut i64) -> i64 requires { x < 100 } ensures { CLAIM } { let r = x; x = x + 1; r }",
            "result == old(x) && final(x) == result + 1",
            "result == final(x)",
        ),
        // Also after an early return.
        (
            "fn f(x: &mut i64, b: bool) ensures { CLAIM } { x = 1; if b { return; } x = 2; }",
            "final(x) == (if b { 1 } else { 2 })",
            "final(x) == 2",
        ),
        (
            "fn f(s: &mut S) requires { s.x < 100 } ensures { CLAIM } { inc(&mut s.x); }",
            "final(s).x == old(s).x + 1 && final(s).y == old(s).y",
            "final(s) == old(s)",
        ),
        (
            "fn f(a: &mut [i64]) requires { a.len() > 1 } ensures { CLAIM } { a[0] = 7; }",
            "final(a).len() == old(a).len() && final(a)[0] == 7 && final(a)[1] == old(a)[1]",
            "final(a)[1] == 7",
        ),
        // The length can change.
        (
            "fn f(a: &mut [i64]) ensures { CLAIM } { a = [0; 3]; }",
            "final(a).len() == 3",
            "final(a).len() == old(a).len()",
        ),
        // What the caller knows.
        ("fn f(mut x: i64) requires { x == 3 } { inc(&mut x); prove CLAIM; }", "x == 4", "x == 3"),
        ("fn f() { let mut x = 1; silent(&mut x); prove CLAIM; }", "x == x", "x == 1"),
        (
            "fn f() { let mut a = 1; let mut b = 2; let c = a; swap(&mut a, &mut b); prove CLAIM; }",
            "a == 2 && b == 1 && c == 1",
            "a == 1",
        ),
        (
            "fn f() { let mut s = S { x: 1, y: 2 }; let t = s; swap(&mut s.y, &mut s.x); prove CLAIM; }",
            "s == S { x: 2, y: 1 } && t.x == 1",
            "s == t",
        ),
        (
            "fn f(x: &mut i64) requires { x == 3 } { inc(&mut x); inc(&mut x); prove CLAIM; }",
            "x == old(x) + 2",
            "x == old(x)",
        ),
        // `requires` of the callee sees the current value.
        ("fn f(mut x: i64) requires { CLAIM } { x = x / 2; inc(&mut x); }", "x < 200", "x < 201"),
        (
            "fn f(n: u8) { let mut x = 0; let mut i: u8 = 0;
             while i < n && i < 9 invariant { CLAIM } decreases n - i { inc(&mut x); i = i + 1; } }",
            "x == i && i <= 9",
            "x == 0 && i <= 9",
        ),
    ];
    for (src, holds, fails) in cases {
        let with = |claim: &str| verify(&format!("{functions}\n{}", src.replace("CLAIM", claim)));
        let (report, total) = with(holds);
        assert!(report.accepted && total, "{src} {holds}");
        assert!(!with(fails).0.accepted, "{src} {fails}");
    }
    let measure =
        "fn f(n: &mut u64) ensures { final(n) == 0 } decreases old(n) { if n > 0 { n = n - 1; f(&mut n); } }";
    let (report, total) = verify(measure);
    assert!(report.accepted && total);
    let (report, _) = verify(&measure.replace("n = n - 1; ", ""));
    assert!(!report.accepted);
}

/// Elements of arrays as `&mut` arguments. Each program holds with the first text, and not with the second.
#[test]
fn elements_as_arguments() {
    let functions = "fn swap(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) }
            { let t = x; x = y; y = t; }
        fn silent(x: &mut i64) { }
        fn byte(x: &mut u8) { }
        fn next(i: &mut u64) -> i64 requires { i < 9 } ensures { final(i) == old(i) + 1, result == 5 } { i = i + 1; 5 }
        fn set(x: &mut i64, n: i64) ensures { final(x) == n } { x = n; }";
    let cases = [
        // They have to exist, and to be different.
        (
            "fn f(a: &mut [i64], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { swap(&mut a[i], &mut a[j]); }",
            "i != j",
            "true",
        ),
        ("fn f(a: &mut [i64], i: u64) requires { HERE } { silent(&mut a[i]); }", "i < a.len()", "i <= a.len()"),
        ("fn f(a: &mut [i64], i: i64) requires { i < a.len(), HERE } { silent(&mut a[i]); }", "i >= 0", "true"),
        (
            "fn f(a: &mut [i64], i: u64, j: u64) requires { i < a.len(), j < a.len(), i != j } ensures { HERE }
             { swap(&mut a[i], &mut a[j]); }",
            "final(a).len() == old(a).len() && final(a)[i] == old(a)[j] && final(a)[j] == old(a)[i]
             && (forall k in 0..old(a).len(): k != i && k != j ==> final(a)[k] == old(a)[k])",
            "final(a)[i] == old(a)[i]",
        ),
        (
            "fn f(a: &mut [i64]) requires { a.len() == 2 } { let b = a; swap(&mut a[1], &mut a[0]); prove HERE; }",
            "permutation(a, b) && a[0] == b[1]",
            "a == b",
        ),
        // Only what `ensures` and the type say is known about the element, and everything about the others.
        (
            "fn f(a: &mut [i64], i: u64) requires { i < a.len() } { silent(&mut a[i]); prove HERE; }",
            "forall k in 0..a.len(): k != i ==> a[k] == old(a)[k]",
            "a[i] == old(a)[i]",
        ),
        (
            "fn f(a: &mut [u8]) requires { a.len() > 0 } { byte(&mut a[0]); prove HERE; }",
            "a[0] <= 255",
            "a[0] <= 254",
        ),
        // The index is that of before `next`, and the array has the element after it.
        (
            "fn f(a: &mut [i64], mut i: u64) requires { i < 9, i + 1 < a.len() } {
                set(&mut a[i], next(&mut i)); prove HERE; }",
            "i == old(i) + 1 && a[i - 1] == 5",
            "a[i] == 5",
        ),
    ];
    for (src, holds, fails) in cases {
        let with = |text: &str| verify(&format!("{functions}\n{}", src.replace("HERE", text)));
        let (report, total) = with(holds);
        assert!(report.accepted && total, "{src} {holds}");
        assert!(!with(fails).0.accepted, "{src} {fails}");
    }
    let path = format!("{}/../../examples/sort.troth", env!("CARGO_MANIFEST_DIR"));
    let by_hand = "        let t = a[i];\n        a[i] = a[m];\n        a[m] = t;\n";
    let src = std::fs::read_to_string(path).unwrap() + functions;
    assert_eq!(src.matches(by_hand).count(), 1);
    let call = "if m != i { swap(&mut a[i], &mut a[m]); }";
    assert!(verify(&src.replace(by_hand, call)).0.accepted);
    assert!(!verify(&src.replace(by_hand, "swap(&mut a[i], &mut a[m]);")).0.accepted);
}

/// Each program has to verify with the first text for `HERE`, and must not with the second.
fn holds_and_fails(functions: &str, cases: &[(&str, &str, &str)]) {
    let mut wrong = vec![];
    for (src, holds, fails) in cases {
        let with = |text: &str| verify(&format!("{functions}\n{}", src.replace("HERE", text)));
        let (report, total) = with(holds);
        if !report.accepted || !total {
            wrong.push(format!("refused: {src} {holds}"));
        }
        if with(fails).0.accepted {
            wrong.push(format!("accepted: {src} {fails}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn arrays_of_structs() {
    let functions = "struct O { key: i64, id: i64, qty: u8 }
        struct Two { a: O, b: (bool, u8) }
        struct Side { orders: [O], len: u64 }
        spec fn same_key(a: [O], b: [O]) -> bool { a.len() == b.len() && (forall k in 0..a.len(): a[k].key == b[k].key) }
        fn keep(a: [O]) -> [O] ensures { result == a } { a }
        fn some() -> [O] { [O { key: 1, id: 2, qty: 3 }; 4] }
        fn put(a: &mut [O], i: u64, o: O) requires { i < a.len() }
            ensures { final(a).len() == old(a).len(), final(a)[i] == o, forall k in 0..old(a).len(): k != i ==> final(a)[k] == old(a)[k] }
            { a[i] = o; }";
    let cases = [
        // Reads and stores have one bounds check, of the index and of this array.
        ("fn f(a: [O], i: u64) -> O requires { HERE } { a[i] }", "i < a.len()", "i <= a.len()"),
        ("fn f(a: [O], i: i64) -> u8 requires { HERE } { a[i].qty }", "0 <= i && i < a.len()", "i < a.len()"),
        ("fn f(mut a: [O], i: u64, o: O) requires { HERE } { a[i] = o; }", "i < a.len()", "i <= a.len()"),
        ("fn f(mut a: [O], i: i64) requires { HERE } { a[i].qty = 1; }", "0 <= i && i < a.len()", "i < a.len()"),
        // The check of `b[i]` stays, although nothing is read from it.
        (
            "fn f(a: [O], b: [O], i: u64) -> i64 requires { i < a.len(), HERE } { (a[i], b[i]).0.key }",
            "b.len() == a.len()",
            "true",
        ),
        // A store to one field changes that one, and no other field or element.
        (
            "fn f(mut a: [O], i: u64) requires { i < a.len() } { a[i].qty = 7; prove HERE; }",
            "a[i].qty == 7 && a[i].id == old(a)[i].id && a[i].key == old(a)[i].key && same_key(a, old(a))",
            "a[i] == old(a)[i]",
        ),
        (
            "fn f(mut a: [O], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { a[i].qty = 7; prove a[j] == old(a)[j]; }",
            "i != j",
            "true",
        ),
        // The whole element with all of its fields.
        (
            "fn f(mut a: [O], i: u64, o: O) requires { i < a.len() } { a[i] = O { qty: o.qty, id: o.id, key: o.key }; prove HERE; }",
            "a[i] == o",
            "a[i].id == o.key",
        ),
        ("fn f(mut a: [O], o: O) requires { a.len() == 2 } { a[1] = o; prove HERE; }", "a[1] == o", "a[0] == o"),
        // The index and the value are those of before the store.
        (
            "fn f(mut a: [O]) requires { a.len() == 9, 0 <= a[0].key, a[0].key < 9 } { a[a[0].key] = a[1]; prove HERE; }",
            "a[old(a)[0].key] == old(a)[1]",
            "a[1] == a[2]",
        ),
        // Nested structs and tuples.
        (
            "fn f(mut a: [Two], n: u8) requires { a.len() > 0 } { a[0].a.qty = n; a[0].b = (true, 3); prove HERE; }",
            "a[0].a.qty == n && a[0].b == (true, 3) && a[0].a.id == old(a)[0].a.id",
            "a[0].b.1 == n",
        ),
        ("fn f(a: [(bool, u8)]) requires { a.len() > 0 } { prove HERE; }", "a[0].1 <= 255", "a[0].1 <= 254"),
        // Equal means equal in every field, also in the last one.
        (
            "fn f(a: [O], b: [O]) requires { a.len() == b.len(), forall k in 0..a.len(): a[k].key == b[k].key && a[k].id == b[k].id HERE }
             { prove a == b; }",
            "&& a[k].qty == b[k].qty",
            "",
        ),
        ("fn f(a: [O], b: [O]) requires { a == b } { prove HERE; }", "b.len() == a.len()", "a.len() > 0"),
        ("fn f(a: [O], b: [O], i: u64) requires { a == b, i < a.len() } { prove HERE; }", "a[i] == b[i]", "a[i] == b[0]"),
        // The length.
        ("fn f(n: u8) -> [O] ensures { HERE } { [O { key: 1, id: 2, qty: n }; n] }", "result.len() == n", "result.len() > 0"),
        (
            "fn f(n: u8) -> [O] ensures { HERE } { [O { key: 1, id: 2, qty: n }; n] }",
            "forall k in 0..result.len(): result[k].qty == n && result[k].id == 2",
            "forall k in 0..result.len(): result[k].qty == 2",
        ),
        ("fn f(n: i64) requires { HERE } { let a = [(n, n); n]; }", "n >= 0", "true"),
        // Through calls, results and `&mut` arguments, where the caller learns only what `ensures` says.
        ("fn f(a: [O], i: u64) requires { i < a.len() } { let b = keep(a); prove HERE; }", "b[i] == a[i]", "b[i].id == a[i].key"),
        ("fn f() { let b = some(); if 0 < b.len() { let x = b[0].qty; prove HERE; } }", "x == b[0].qty", "x == 3"),
        (
            "fn f(s: &mut Side, o: O) requires { s.orders.len() > 3 } { put(&mut s.orders, 3, o); prove HERE; }",
            "s.orders[3] == o && s.orders[2] == old(s).orders[2] && s.len == old(s).len",
            "s.orders[3].id == old(s).orders[3].id",
        ),
        // After branches that change different fields.
        (
            "fn f(mut a: [O], c: bool) requires { a.len() > 1 } {
                if c { a[0].key = 1; } else { a[1].id = 2; } a[0].qty = 3; prove HERE; }",
            "a.len() == old(a).len() && a[1].key == old(a)[1].key && (c ==> a[0].key == 1)",
            "a[0].key == 1",
        ),
        (
            "fn f(a: [O], b: [O], c: bool) requires { a.len() > 1, b.len() > 2 } { let d = if c { a } else { b }; let x = d[1].id; prove HERE; }",
            "c ==> x == a[1].id",
            "x == a[1].id",
        ),
        // In a loop, also in its condition.
        (
            "fn f(a: [O], n: i64) -> u64
                ensures { result <= a.len(), HERE }
             {
                let mut i: u64 = 0;
                while i < a.len() && a[i].id != n invariant { i <= a.len(), forall k in 0..i: a[k].id != n } decreases a.len() - i { i = i + 1; }
                i
             }",
            "result < a.len() ==> a[result].id == n",
            "result < a.len() ==> a[result].key == n",
        ),
        (
            "fn f(mut a: [O]) {
                let mut i: u64 = 0;
                while i < a.len() invariant { i <= a.len(), forall k in 0..i: a[k].qty == 0 } decreases a.len() - i { a[i].qty = 0; i = i + 1; }
                prove HERE; }",
            "forall k in 0..a.len(): a[k].qty == 0",
            "forall k in 0..a.len(): a[k].id == 0",
        ),
        // An index in a contract has to exist.
        ("fn f(a: [O]) requires { HERE a[0] == a[1] } { }", "a.len() > 1,", "a.len() > 0,"),
    ];
    holds_and_fails(functions, &cases);
}

/// Literals, enums in elements, and elements and their parts as `&mut` arguments.
#[test]
fn parts_of_elements() {
    let functions = "struct P { x: i64, y: i64 } enum E { A, B(i64), C(bool, P) } struct W { n: i64, e: E }
        fn set(x: &mut i64, n: i64) ensures { final(x) == n } { x = n; }
        fn swap(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) } { let t = x; x = y; y = t; }
        fn exchange(x: &mut P, y: &mut P) ensures { final(x) == old(y), final(y) == old(x) } { let t = x; x = y; y = t; }
        fn both(p: &mut P, y: &mut i64) ensures { final(p) == old(p), final(y) == 0 } { y = 0; }
        fn reset(e: &mut E) ensures { final(e) == E::A } { e = E::A; }";
    holds_and_fails(
        functions,
        &[
            // Literals.
            (
                "fn f(p: P, q: P) -> [P] ensures { HERE } { [p, q] }",
                "result.len() == 2 && result[0] == p && result[1] == q",
                "result[0].x == q.x",
            ),
            (
                "fn f(p: P) { let a = [P { y: p.x, x: p.y }, p]; prove HERE; }",
                "a[0].x == a[1].y && a[0].y == a[1].x",
                "a[0].x == a[1].x",
            ),
            ("fn f(p: P, i: u64) requires { HERE } { let q = [p, p, p][i]; prove q == p; }", "i < 3", "i <= 3"),
            // An element as an argument needs a bounds check.
            ("fn f(mut a: [P], i: u64) requires { HERE } { exchange_with(&mut a[i]); } fn exchange_with(p: &mut P) { }", "i < a.len()", "i <= a.len()"),
            ("fn f(mut a: [P], i: i64) requires { i < a.len(), HERE } { set(&mut a[i].y, 1); }", "i >= 0", "i >= -1"),
            // What the callee says about its parameter is about this part. Everything else stays.
            (
                "fn f(mut a: [P], i: u64, n: i64) requires { i < a.len() } { set(&mut a[i].y, n); prove HERE; }",
                "a[i].y == n && a[i].x == old(a)[i].x && a.len() == old(a).len()
                    && (forall k in 0..a.len(): k != i ==> a[k] == old(a)[k]) && (forall k in 0..a.len(): a[k].x == old(a)[k].x)",
                "a[i].x == n",
            ),
            (
                "fn f(mut a: [P], i: u64, n: i64) requires { i < a.len() } { set(&mut a[i].y, n); prove HERE; }",
                "a[i].y == n",
                "a[i].y == old(a)[i].y",
            ),
            (
                "fn f(mut a: [P], i: u64, j: u64) requires { i < a.len(), j < a.len(), i != j }
                    { exchange(&mut a[i], &mut a[j]); prove HERE; }",
                "a[i] == old(a)[j] && a[j] == old(a)[i]",
                "a[i] == old(a)[i]",
            ),
            // Elements of the same array need different indices,
            ("fn f(mut a: [P], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { exchange(&mut a[i], &mut a[j]); }", "i != j", "true"),
            ("fn f(mut a: [P], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { swap(&mut a[i].x, &mut a[j].x); }", "i < j", "i <= j"),
            ("fn f(mut a: [P], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { both(&mut a[i], &mut a[j].y); }", "i != j", "true"),
            // but different fields don't, also of the same element.
            (
                "fn f(mut a: [P], i: u64, j: u64) requires { i < a.len(), j < a.len() } { swap(&mut a[i].x, &mut a[j].y); prove HERE; }",
                "a[i].x == old(a)[j].y && a[j].y == old(a)[i].x",
                "a[i].x == old(a)[i].x",
            ),
            (
                "fn f(mut a: [P], i: u64) requires { i < a.len() } { swap(&mut a[i].x, &mut a[i].y); prove HERE; }",
                "a[i].x == old(a)[i].y && a[i].y == old(a)[i].x",
                "a[i] == old(a)[i]",
            ),
            // Enums in elements.
            (
                "fn f(n: i64) -> [E] ensures { HERE } { [E::A, E::B(n), E::C(true, P { x: n, y: 1 })] }",
                "result[0] == E::A && result[1] == E::B(n) && result[2] == E::C(true, P { x: n, y: 1 })",
                "result[0] == E::B(0)",
            ),
            (
                "fn f(a: [E], i: u64) -> i64 requires { i < a.len() } ensures { HERE }
                    { match a[i] { E::A => 1, E::B(n) => n, E::C(b, p) => if b { p.x } else { p.y } } }",
                "a[i] == E::B(5) ==> result == 5",
                "a[i] != E::A ==> result == 5",
            ),
            (
                "fn f(mut a: [W], i: u64) requires { i < a.len() } { reset(&mut a[i].e); prove HERE; }",
                "a[i].e == E::A && a[i].n == old(a)[i].n",
                "a[i] == old(a)[i]",
            ),
            (
                "fn f(mut a: [E], b: [E]) requires { a == b, a.len() > 1 } { a[0] = E::B(2); a[0] = b[0]; prove HERE; }",
                "a[0] == b[0] && a[1] == b[1]",
                "a[0] == b[1]",
            ),
            // A match in a contract.
            (
                "fn f(mut a: [E]) requires { a.len() > 0, HERE } { a[0] = match a[0] { E::B(n) => E::B(n - 1), _ => a[0] }; }",
                "match a[0] { E::B(n) => n > 0, _ => true }",
                "match a[0] { E::B(n) => true, _ => false }",
            ),
        ],
    );
}

/// Elements that move by one, with a second array for the proof. That it is equal to the first one doesn't have to be said.
#[test]
fn shifted_elements_are_a_permutation() {
    let file = include_str!("../../../research/models/permutation/shift.troth");
    assert_eq!(file.matches("  prove a == g;\n").count(), 2);
    let file = file.replace("  prove a == g;\n", "");
    let (insert, rotate) = file.split_once("fn rotate").expect("has both");
    let hole = |src: &str, line: &str| {
        assert_eq!(src.matches(line).count(), 1, "{line}");
        src.replace(line, "HERE")
    };
    let insert = hole(insert, "  a[j] = x;");
    let rotate = hole(&format!("fn rotate{rotate}"), "    a[j] = a[j + 1];");
    let cases = [
        (&*insert, "a[j] = x;", "a[j] = 0;"),
        (&*insert, "a[j] = x;", ""),
        (&*rotate, "a[j] = a[j + 1];", "a[j] = a[j];"),
    ];
    holds_and_fails("", &cases);
}

/// A call that leaves all other elements as they are, where an element is a struct. What was known about them goes on being known, also when it is a
/// claim that speaks of several elements at once.
#[test]
fn a_call_keeps_the_other_structs() {
    let functions = "struct T { kind: u8, open: u64 }
        spec fn fits(t: [T], i: u64) -> bool {
            if t[i].open == 1000 { i == 0 && t[i].kind != 2 }
            else { t[i].open < i && t[t[i].open].kind == 1 && (if t[i - 1].kind == 1 { t[i].kind != 3 } else { t[i].kind == 2 || t[i].kind == 3 }) }
        }
        spec fn opens(t: [T], i: u64) -> bool {
            if t[i].kind == 1 { t[i + 1].open == i }
            else if t[i].kind == 2 { t[i].open < i && t[i + 1].open == t[t[i].open].open }
            else { t[i + 1].open == t[i].open }
        }
        fn set(t: &mut [T], i: u64, open: u64)
            requires { i < t.len() }
            ensures {
                final(t).len() == old(t).len(), final(t)[i].open == open, final(t)[i].kind == old(t)[i].kind,
                forall k in 0..i: final(t)[k] == old(t)[k],
            }
        { t[i].open = open; }";
    let keeps = "fn keeps(t: &mut [T], n: u64, open: u64)
        requires {
            n + 1 < t.len(), n < 1000, forall i in 0..n + 1: fits(t, i), forall i in 0..n: opens(t, i),
            forall i in 0..n + 1: t[i].open == 1000 || t[i].open < i,
            t[n].kind == 1 ==> open == n, t[n].kind == 2 ==> t[n].open < n && open == t[t[n].open].open,
            t[n].kind != 1 && t[n].kind != 2 ==> open == t[n].open,
        }
        ensures { forall i in 0..n + 1: fits(final(t), i), forall i in 0..n: opens(final(t), i) }
        { set(&mut t, HERE, open); }";
    holds_and_fails(functions, &[(keeps, "n + 1", "n")]);
}

/// A contract can speak of a sum, or of the number that a text says, with an array of the values in between. SUMS.md says so.
#[test]
fn sums_with_an_array_of_the_values_in_between() {
    let digits = include_str!("../../../research/models/sums/digits.troth");
    let total = include_str!("../../../research/models/sums/total.troth");
    for (src, right, wrong) in [
        (digits, "(rest[len] % 10)", "(rest[len] % 9)"),
        (digits, "text[i] = back[len - 1 - i];", "text[i] = back[i];"),
        (digits, "n * 10 + (text[i] as i64 - 48)", "n * 10 + (text[i] as i64 - 47)"),
        (digits, "    only_one(text, at, again);", ""),
        (digits, "requires { says(text, a), says(text, b) }", "requires { says(text, a) }"),
        (total, "sums[j] = sums[j] - n;", ""),
    ] {
        assert_eq!(src.matches(right).count(), 1, "{right}");
        holds_and_fails("", &[(&src.replace(right, "HERE"), right, wrong)]);
    }
}

#[test]
fn permutations_of_structs() {
    let functions = "struct P { x: i64, y: i64 } struct Q { p: P, b: bool } enum E { A, B(i64), C(bool, P) }
        fn exchange(a: &mut P, b: &mut P) ensures { final(a) == old(b), final(b) == old(a) } { let t = a; a = b; b = t; }
        fn shuffle(a: &mut [P]) ensures { permutation(final(a), old(a)) } { }";
    let swap = "requires { i < a.len(), j < a.len() } ensures { permutation(result, old(a)) }";
    let cases = [
        // Both elements with all of their fields.
        ("fn f(mut a: [P], i: u64, j: u64) -> [P] SWAP { HERE a }", "let t = a[i]; a[i] = a[j]; a[j] = t;", "let t = a[i].x; a[i].x = a[j].x; a[j].x = t;"),
        ("fn f(mut a: [P], i: u64, j: u64) -> [P] SWAP { HERE a }", "let t = a[i]; a[i] = a[j]; a[j] = t;", "let t = a[i]; a[i] = a[j]; a[j].x = t.x;"),
        (
            "fn f(mut a: [P], i: u64, j: u64) -> [P] SWAP
                { let t = a[i]; a[i].x = a[j].x; a[i].y = a[j].y; a[j].x = HERE; a[j].y = t.y; a }",
            "t.x",
            "t.y",
        ),
        ("fn f(mut a: [P], i: u64, j: u64) -> [P] SWAP { if HERE { exchange(&mut a[i], &mut a[j]); } a }", "i != j", "i <= j"),
        ("fn f(mut a: [Q], i: u64, j: u64) -> [Q] SWAP { let t = a[i]; a[i] = a[j]; HERE a }", "a[j] = t;", "a[j].p = t.p;"),
        ("fn f(mut a: [E], i: u64, j: u64) -> [E] SWAP { let t = a[i]; a[i] = a[j]; a[j] = HERE; a }", "t", "E::A"),
        (
            "fn f(mut a: [(i64, u8)], i: u64, j: u64) -> [(i64, u8)] SWAP { let t = a[i]; a[i] = a[j]; a[j] = HERE; a }",
            "t",
            "(t.0, 0)",
        ),
        // Element by element, not field by field: (1, 1), (2, 2) is no rearrangement of (1, 2), (2, 1).
        (
            "fn f() { let a = [P { x: 1, y: 1 }, P { x: 2, y: 2 }]; let mut b = a; HERE prove permutation(a, b); }",
            "b[0] = a[1]; b[1] = a[0];",
            "b[0].y = 2; b[1].y = 1;",
        ),
        // Every rearrangement is one of the other way round, and of a rearrangement.
        ("fn f(a: [P], b: [P], c: [P]) requires { permutation(a, b), HERE } { prove permutation(a, c); }", "permutation(c, b)", "c.len() == b.len()"),
        ("fn f(mut a: [P]) { shuffle(&mut a); shuffle(&mut a); prove HERE; }", "permutation(old(a), a)", "a == old(a)"),
        ("fn f(mut a: [P]) { shuffle(&mut a); prove HERE; }", "a.len() == old(a).len()", "a.len() > 0"),
        ("fn f(a: [P], b: [P]) requires { HERE } { prove permutation(a, b); }", "a == b", "a.len() == b.len()"),
        // A sort needs both.
        (
            "fn sort(a: &mut [P])
                ensures { forall k in 1..final(a).len(): final(a)[k - 1].x <= final(a)[k].x, permutation(final(a), old(a)) }
             {
                let mut i: u64 = 0;
                while i < a.len()
                    invariant {
                        i <= a.len(), permutation(a, old(a)), forall k in 1..i: a[k - 1].x <= a[k].x,
                        forall k in i..a.len(): i > 0 ==> a[i - 1].x <= a[k].x,
                    }
                    decreases a.len() - i
                {
                    let mut low = i;
                    let mut j = i + 1;
                    while j < a.len()
                        invariant { i <= low, low < a.len(), i < j, j <= a.len(), forall k in i..j: a[low].x <= a[k].x }
                        decreases a.len() - j
                    {
                        if a[j].x < a[low].x { low = j; }
                        j = j + 1;
                    }
                    let t = a[i];
                    HERE
                    a[low] = t;
                    i = i + 1;
                }
             }",
            "a[i] = a[low];",
            "a[i].x = a[low].x;",
        ),
    ]
    .map(|(src, holds, fails)| (src.replace("SWAP", swap), holds, fails));
    let cases: Vec<_> = cases.iter().map(|(src, holds, fails)| (src.as_str(), *holds, *fails)).collect();
    holds_and_fails(functions, &cases);
}

/// An array `p` says where in `a` each element of `b` is. Every condition is needed.
#[test]
fn permutations_by_positions() {
    let types = "struct P { x: i64, y: i64 } enum E { A, B(i64) }";
    let claim = |ty: &str, index: &str, conditions: &str| {
        format!(
            "fn f(a: [{ty}], b: [{ty}], p: [{index}]) requires {{ {conditions} }} {{ prove permutation(b, a); }}"
        )
    };
    let same = "p.len() == b.len()";
    let twice = "forall i in 0..b.len(): forall j in 0..i: p[j] != p[i]";
    let element = "forall i in 0..b.len(): p[i] < a.len() && b[i] == a[p[i]]";
    let cases = [
        (claim("i64", "u64", &format!("{same}, HERE, {element}, {twice}")), "b.len() == a.len()", "b.len() < a.len()"),
        (claim("i64", "u64", &format!("{same}, b.len() == a.len(), {element}, HERE")), twice, "a.len() < 3"),
        (
            claim("i64", "u64", &format!("{same}, b.len() == a.len(), HERE, {twice}")),
            element,
            "forall i in 0..b.len(): p[i] < a.len() ==> b[i] == a[p[i]]",
        ),
        (
            claim("i64", "i64", &format!("{same}, b.len() == a.len(), HERE, {twice}")),
            "forall i in 0..b.len(): 0 <= p[i] && p[i] < a.len() && b[i] == a[p[i]]",
            "forall i in 0..b.len(): p[i] < a.len() && (0 <= p[i] ==> b[i] == a[p[i]])",
        ),
        // Every field of an element.
        (
            claim("P", "u64", &format!("{same}, b.len() == a.len(), HERE, {twice}")),
            element,
            "forall i in 0..b.len(): p[i] < a.len() && b[i].x == a[p[i]].x",
        ),
        // Both the other way around, and with a swap in between.
        (
            "fn f(a: [i64], mut b: [i64], p: [u64]) requires { b.len() == a.len(), a.len() > 1, p.len() == b.len(), ELEMENT, TWICE }
                { let t = b[0]; b[0] = b[1]; b[1] = HERE; prove permutation(a, b); }"
                .replace("ELEMENT", "forall i in 0..b.len(): p[i] < a.len() && a[p[i]] == b[i]")
                .replace("TWICE", twice),
            "t",
            "b[0]",
        ),
        // Elements that go to another array from both ends.
        (
            "fn f(a: [i64], x: i64) -> [i64] ensures { permutation(result, a) }
            {
                let mut b = a;
                let mut p: [u64] = [0; a.len()];
                let mut lo: u64 = 0;
                let mut hi = a.len();
                let mut i: u64 = 0;
                while i < a.len()
                    invariant {
                        lo <= hi, hi <= a.len(), lo + (a.len() - hi) == i, b.len() == a.len(), p.len() == a.len(),
                        forall k in 0..a.len(): k < lo || hi <= k ==> p[k] < i && b[k] == a[p[k]],
                        forall k in 0..a.len(): forall l in 0..k: (k < lo || hi <= k) && (l < lo || hi <= l) ==> p[l] != p[k],
                    }
                    decreases a.len() - i
                {
                    if a[i] < x { b[lo] = a[i]; p[lo] = i; lo = lo + 1; } else { hi = hi - 1; HERE p[hi] = i; }
                    i = i + 1;
                }
                b
            }"
            .into(),
            "b[hi] = a[i];",
            "b[hi] = x;",
        ),
    ];
    let cases: Vec<_> = cases.iter().map(|(src, holds, fails)| (src.as_str(), *holds, *fails)).collect();
    holds_and_fails(types, &cases);
    // `==` of enums says nothing about the values of the other variants, and core compares those too.
    let enums = claim("E", "u64", &format!("{same}, b.len() == a.len(), {element}, {twice}"));
    assert!(!verify(&format!("{types} {enums}")).0.accepted);
}

/// What stands in the way of a right guess: several columns, whose writes can be left out one by one, a first one without an equation, because
/// it is an enum, facts that say of a few elements that they are equal, and facts about a single field.
#[test]
fn wrong_guesses_hide_no_permutation() {
    let types = "enum E { A, B } struct P { x: i64, y: i64, z: i64, w: i64 }";
    let shift = |ty: &str| {
        format!(
            "fn f(a: [{ty}], g: [{ty}], c: [{ty}], j: u64, e: {ty}) -> [{ty}]
                requires {{ j < a.len(), g.len() == a.len(), permutation(g, c), HERE, forall k in 0..a.len(): k != j ==> g[k] == a[k] }}
                ensures {{ permutation(result, c) }}
            {{ let mut b = a; b[j] = e; b }}"
        )
    };
    let few =
        (0..5).map(|n| format!("forall k in 0..b.len(): k < x{n} ==> b[k] == a[k]")).collect::<Vec<_>>();
    let few = format!(
        "fn f(a: [i64], b: [i64], p: [u64], x0: u64, x1: u64, x2: u64, x3: u64, x4: u64)
            requires {{ a.len() == b.len(), p.len() == b.len(), {}, forall k in 0..b.len(): p[k] < a.len() && b[k] == a[p[k]],
                forall k in 0..b.len(): forall l in 0..k: HERE }}
        {{ prove permutation(b, a); }}",
        few.join(", ")
    );
    let first =
        "fn f(a: [(E, i64)], b: [(E, i64)]) requires { a.len() == b.len(), forall k in 0..b.len(): HERE }
        { prove permutation(b, a); }";
    // Where each field comes from, in an order of its own.
    let own: String = ["x", "y", "z", "w"]
        .map(|x| format!("forall k in 0..b.len(): {x}[k] < b.len() && b[k].{x} == a[{x}[k]].{x},"))
        .concat();
    let own = format!(
        "fn f(a: [P], b: [P], x: [u64], y: [u64], z: [u64], w: [u64], p: [u64])
            requires {{ a.len() == b.len(), p.len() == b.len(), x.len() == b.len(), y.len() == b.len(), z.len() == b.len(), w.len() == b.len(),
                {own} forall k in 0..b.len(): p[k] < b.len() && HERE, forall k in 0..b.len(): forall l in 0..k: p[l] != p[k] }}
        {{ prove permutation(b, a); }}"
    );
    let cases = [
        (&*own, "b[k] == a[p[k]]", "b[k].x == a[p[k]].x"),
        (&*shift("i64"), "g[j] == e", "g[j] == c[j]"),
        (&shift("(i64, i64)"), "g[j] == e", "g[j].0 == e.0"),
        (&shift("P"), "g[j] == e", "g[j].w == e.w"),
        (&few, "p[l] != p[k]", "p[l] != p[k] || x0 > 4"),
        (first, "b[k] == a[k]", "b[k].1 == a[k].1"),
    ];
    holds_and_fails(types, &cases);
}

/// A contract such as `final(a) == old(b)` gives new values for each field, which are equal to the elements before.
#[test]
fn wide_structs_are_swapped_by_a_call() {
    let fields = (0..20).map(|i| format!("f{i}: i64")).collect::<Vec<_>>().join(", ");
    let src = format!(
        "struct P {{ {fields} }}
        fn swap(a: &mut P, b: &mut P) ensures {{ final(a) == old(b), HERE }} {{ let t = a; a = b; b = t; }}
        fn f(a: &mut [P], i: u64, j: u64) requires {{ i < j, j < a.len() }} ensures {{ permutation(final(a), old(a)) }}
            {{ swap(&mut a[i], &mut a[j]); }}"
    );
    holds_and_fails("", &[(&src, "final(b) == old(a)", "final(b).f0 == old(a).f0")]);
}

/// The lowering claims equal lengths only for variables that exist outside of the branch or the loop. Of one that is declared
/// inside, nothing is known on the other way.
#[test]
fn arrays_of_structs_in_branches() {
    let types = "struct P { x: i64, y: i64 } struct S { ps: [P], n: u64 }
        enum E { A([P]), B } enum F { A, B([P]), C([P]), D(S) }
        fn make(a: &mut [P]) { a = [P { x: 1, y: 2 }; 3]; }";
    let verified = [
        "fn f(c: bool) { if c { let b = [P { x: 1, y: 2 }; 3]; } }",
        "fn f(c: bool) { if c { } else { let b = [P { x: 1, y: 2 }; 3]; } }",
        "fn f(c: bool, a: [P], i: u64) -> i64 requires { i < a.len() } { if c { let b = a; b[i].x } else { a[i].y } }",
        "fn f(c: bool, a: [P]) -> u64 { if c { let b = a; return b.len(); } 0 }",
        "fn f(c: bool, s: S) -> u64 { if c { let t = s; t.n } else { 1 } }",
        "fn f(c: bool, a: [P]) { if c { let mut t = a; make(&mut t); } }",
        "fn f(e: E) -> u64 { match e { E::A(ps) => ps.len(), E::B => 0 } }",
        "fn f(e: E) -> u64 { match e { E::B => 0, _ => 1 } }",
        // The body of `_` is there once for `A` and once for `C` and `D`, with the same variables.
        "fn f(e: F, a: [P]) -> u64 { match e { F::B(ps) => ps.len(), _ => { let mut b = a; make(&mut b); b = a; b.len() } } }",
        "fn f(e: F, a: [P]) -> u64 { match e { F::B(ps) => ps.len(), F::D(s) => s.ps.len(), _ => { let b = a; if b.len() > 3 { let c = b; return c.len(); } 1 } } }",
        "fn f(a: [P]) { let mut i: u64 = 0;
            while i < a.len() invariant { i <= a.len() } decreases a.len() - i { let before = a; if i > 3 { let c = before; } i = i + 1; } }",
        // Declared before, and assigned on one way.
        "fn f(c: bool, d: bool, a: [P]) { let mut b = a; if c { b = [P { x: 1, y: 2 }; 3]; } else if d { let e = b; b = a; }
            if b.len() > 0 { let x = b[0].x; let y = b[0].y; } }",
        "fn f(c: bool, mut a: [P]) requires { a.len() > 0 } { if c { make(&mut a); prove a.len() >= 0; } if a.len() > 0 { let y = a[a.len() - 1].y; } }",
        "fn f(a: [P]) { let mut i: u64 = 0; let mut b = a;
            while i < 9 invariant { i <= 9 } decreases 9 - i { let mut c = b; if i > 3 { c = a; } b = c; i = i + 1; }
            if b.len() > 0 { let y = b[0].y; } }",
    ];
    for f in verified {
        let (report, total) = verify(&format!("{types} {f}"));
        assert!(report.accepted && total, "{f}");
    }
    // Without the claims after each `if`, the last line is too hard for the search.
    let chain = |i: usize| {
        let arm = |j: usize| format!("if n == {} {{ b[0].f{} = {i}; }}", i * 5 + j, j % 4);
        (0..5).map(arm).collect::<Vec<_>>().join(" else ")
    };
    let chains = (0..16).map(chain).collect::<Vec<_>>().join("\n");
    let many = format!(
        "struct P {{ f0: i64, f1: i64, f2: i64, f3: i64 }}
        fn f(a: [P], n: i64) -> [P] requires {{ a.len() > 0 }} {{ let mut b = a; {chains} let e = b[0]; b }}"
    );
    assert!(verify(&many).0.accepted);
}

#[test]
fn enums() {
    let e = "enum E { A, B(i64), C(i64, bool), D([i64]) } spec fn n(e: E) -> i64 { match e { E::B(x) => x, _ => 0 } }";
    let accepted = [
        "fn f(e: E) -> i64 ensures { result == n(e) } { match e { E::B(x) => x, _ => 0 } }",
        "fn f() { prove E::A != E::B(0); prove E::B(1) == E::B(1); prove n(E::C(5, true)) == 0; }",
        "fn f(e: E, x: i64) requires { e == E::B(x) } { prove n(e) == x; match e { E::B(y) => { prove x == y; } _ => { assert false; } } }",
        // What isn't there doesn't matter.
        "fn f(e: E) requires { match e { E::C(_, on) => on, _ => false } } { match e { E::C(x, on) => { prove e == E::C(x, true); assert on; } _ => { prove false; } } }",
        "fn f(mut e: E) -> E ensures { result == old(e) } { let g = e; e = E::D([1]); match e { E::D(a) => { assert a[0] == 1; } _ => { assert false; } } g }",
        "fn f(e: E) -> E ensures { result == e } { match e { E::A => E::A, E::B(x) => E::B(x), E::C(x, b) => E::C(x, b), E::D(a) => E::D(a) } }",
        // A variable of a `match` below and above quantifiers.
        "fn f(e: E) requires { match e { E::D(a) => forall i in 0..a.len(): a[i] > i, _ => true } }
            { match e { E::D(a) => { if a.len() > 3 { prove a[3] > 3; } } _ => {} } }",
        "fn f(a: [i64], e: E) requires { forall i in 0..a.len(): match e { E::B(x) => a[i] > x + i, _ => false } }
            { if a.len() > 3 { prove match e { E::B(x) => a[3] > x + 3, _ => false }; } }",
    ];
    for f in accepted {
        assert!(verify(&format!("{e} {f}")).0.accepted, "{f}");
    }
    let rejected = [
        "fn f(e: E) -> i64 ensures { result == n(e) } { match e { E::C(x, _) => x, _ => 0 } }",
        "fn f(e: E) { prove e == E::A || n(e) != 0; }",
        "fn f(e: E, g: E) requires { n(e) == n(g) } { prove e == g; }",
        "fn f(e: E, g: E) requires { e != g } { prove n(e) != n(g); }",
        "fn f() { prove E::A == E::B(0); }",
        "fn f() { prove E::B(0) == E::C(0, false); }",
        "fn f() { prove E::B(1) == E::B(2); }",
        "fn f() { prove E::C(1, true) == E::C(1, false); }",
        "fn f(e: E) { match e { E::B(x) => { assert x == 0; } _ => {} } }",
        "fn f(e: E) { match e { E::A => {} _ => { assert false; } } }",
        "fn f(e: E) { match e { E::A => { assert false; } _ => {} } }",
        // Knows nothing about the enum after the loop.
        "fn f(n: u8) { let mut e = E::A; let mut i: u8 = 0; while i < n decreases n - i { i = i + 1; e = E::B(1); } prove e == E::A; }",
        "fn f(a: [i64], e: E) requires { match e { E::D(b) => forall i in 0..b.len(): b[i] > i, _ => true } }
            { match e { E::D(b) => { if b.len() > 3 { prove b[3] > 4; } } _ => {} } }",
        "fn f(a: [i64], e: E) requires { forall i in 0..a.len(): match e { E::B(x) => a[i] > x + i, _ => true } }
            { if a.len() > 3 { prove match e { E::B(x) => a[3] > x + 3, _ => false }; } }",
        "fn g(e: E) -> E { e } fn f() { let e = g(E::A); prove e == E::A; }",
    ];
    for f in rejected {
        assert!(!verify(&format!("{e} {f}")).0.accepted, "{f}");
    }
}

/// The search may not find proofs of true claims, but false ones must stay rejected.
#[test]
fn permutations_that_do_not_hold() {
    for src in [
        "fn f(a: [i64], b: [i64]) requires { a.len() == b.len() } { prove permutation(a, b); }",
        "fn f(mut a: [i64]) -> [i64] requires { a.len() > 0 } ensures { permutation(result, old(a)) } { a[0] = 1; a }",
        "fn f() { let a = [1, 2, 2]; let b = [1, 1, 2]; prove permutation(a, b); }",
        "fn f() { prove forall k in 0..1: false; } fn g(a: [i64]) -> [i64] ensures { permutation(result, a) } { [0; a.len()] }",
        // Assigns one element twice instead of swapping two.
        "fn f(mut a: [i64]) -> [i64] requires { a.len() == 2 } ensures { permutation(result, old(a)) }
             { a[0] = a[1]; a[1] = a[0]; a }",
    ] {
        assert!(!verify(src).0.accepted, "{src}");
    }
}

/// The length of a new array is an obligation unless its type is narrow enough.
#[test]
fn array_creation() {
    let accepted = [
        "fn f(n: u32) -> [i64] ensures { result.len() == n, forall k in 0..n: result[k] == 7 } { [7; n] }",
        "fn f(a: [i64]) -> [bool] ensures { result.len() == a.len() } { [false; a.len()] }",
        "fn f(n: i64) -> [i64] requires { n >= 0 } { [0; n] }",
        "fn f(x: i64) -> [i64] ensures { result.len() == 3, result[1] == x, result[2] == 5 } { [4, x, 5] }",
        "fn f() -> u64 ensures { result == 9223372036854775807 } { [0; 9223372036854775807].len() }",
    ];
    let rejected = [
        "fn f(n: u64) -> [i64] { [7; n] }",
        "fn f(n: i64) -> [i64] { [7; n] }",
        "fn f(n: i64) -> [i64] requires { n >= -1 } { [0; n] }",
        "fn f(x: i64) -> [i64] ensures { result[0] == x } { [4, x, 5] }",
        "fn f(x: i64) -> [i64] { [1 / x; 0] }",
    ];
    for src in accepted {
        assert!(verify(src).0.accepted, "{src}");
    }
    for src in rejected {
        assert!(!verify(src).0.accepted, "{src}");
    }
}

/// `old(p)` in every place where it is allowed. The differential test can't see invariants and `prove`,
/// because they never run. Each first claim needs the value on entry. Each second one would hold
/// if `old(p)` were the current value.
#[test]
fn old_is_the_value_on_entry() {
    let cases = [
        (
            "fn f(mut x: i64) -> i64 requires { x < 100 } ensures { CLAIM } { x = x + 1; x }",
            "result == old(x) + 1",
            "result == old(x)",
        ),
        (
            "fn f(mut n: u64) { let mut c: u64 = 0;
             while n > 0 invariant { CLAIM } decreases n { n = n - 1; c = c + 1; } }",
            "c + n == old(n)",
            "n == old(n)",
        ),
        (
            "fn f(mut x: i64) requires { x < 100 } { x = x + 1; prove CLAIM; }",
            "old(x) == x - 1",
            "old(x) == x",
        ),
        (
            "fn f(mut a: [i64]) requires { a.len() > 0, a[0] == 3 } { a[0] = 4; prove CLAIM; }",
            "old(a)[0] == 3 && a[0] == 4",
            "old(a)[0] == 4",
        ),
        (
            "struct P { x: i64, y: bool }
             fn f(mut p: P) requires { p.x == 3, p.y } { p.y = false; p.x = 4; prove CLAIM; }",
            "old(p) == P { x: 3, y: true }",
            "old(p) == p",
        ),
    ];
    for (src, on_entry, now) in cases {
        let (report, total) = verify(&src.replace("CLAIM", on_entry));
        assert!(report.accepted && total, "{on_entry}");
        assert!(!verify(&src.replace("CLAIM", now)).0.accepted, "{now}");
    }
    let measure = "fn f(mut n: u64) -> u64 decreases old(n) { if n == 0 { return 0; } n = n - 1; f(n) }";
    let (report, total) = verify(measure);
    assert!(report.accepted && total);
}

/// The code after an `if` is walked once, so obligations grow with the program and not with its paths.
#[test]
fn branches_in_a_row() {
    let count = |steps: [u64; 30]| {
        let ifs: String = (0..30).map(|i| format!("if a[{i}] > 0 {{ n = n + {}; }}\n", steps[i])).collect();
        verify(&format!(
            "fn count(a: [i64]) -> u64 requires {{ a.len() == 30 }} ensures {{ result <= 30 }}
             {{ let mut n: u64 = 0;\n{ifs} n }}"
        ))
        .0
    };
    let mut steps = [1; 30];
    let report = count(steps);
    assert!(report.accepted);
    assert!(report.obs.len() < 100, "{}", report.obs.len());
    steps[17] = 2;
    assert!(!count(steps).accepted);
}

/// What is known after an `if`. Each program holds with the first claim or statement, and not with the second.
#[test]
fn joined_branches() {
    let small =
        "fn small(x: i64) -> i64 ensures { 0 <= result, result <= 10 } { if x < 0 { 0 } else { x % 10 } }";
    let cases = [
        // What a branch learned, here from a contract.
        (
            "fn f(x: i64, b: bool) { let mut y = 0; if b { y = small(x); } HERE }",
            "prove y <= 10;",
            "prove y <= 9;",
        ),
        // It holds only in that branch.
        ("fn f(x: i64) { if x > 0 { prove x >= 1; } HERE }", "prove x > 0 ==> x >= 1;", "prove x >= 1;"),
        // Both sides create variables.
        (
            "fn f(x: i64, b: bool) { let mut y = 0; let mut z = 0;
             if b { y = small(x); } else { z = small(x); } HERE }",
            "prove y == 0 || z == 0;",
            "prove y == z;",
        ),
        (
            "fn f(b: bool, c: bool) { let mut y = 0; if b { if c { y = 1; } else { y = 2; } } HERE }",
            "prove b && !c ==> y == 2;",
            "prove !c ==> y == 2;",
        ),
        (
            "fn f(mut a: [i64], b: bool) requires { a.len() == 3 } { if b { a[0] = 7; } HERE }",
            "prove a.len() == 3 && a[1] == old(a)[1] && (a[0] == 7 || a[0] == old(a)[0]);",
            "prove a[0] == 7;",
        ),
        // There is nothing to join if a branch returns.
        ("fn f(x: i64) { if x > 0 { return; } HERE }", "prove x <= 0;", "prove x > 0;"),
        ("fn f(x: i64) { if x > 0 { } else { return; } HERE }", "prove x > 0;", "prove x <= 0;"),
        ("fn f(x: i64) { if x > 0 { return; } else { HERE } }", "prove x <= 0;", "prove x < 0;"),
        ("fn f(x: i64) { if x > 0 { HERE } else { return; } }", "prove x > 0;", "prove x > 1;"),
        (
            "fn f(mut n: u64, b: bool) { while n > 0 decreases n { if b { HERE } else { n = n / 2; } } }",
            "n = n - 1;",
            "n = n;",
        ),
        (
            "fn f(n: u64, b: bool) { let mut i: u64 = 0;
             if b { while i < n invariant { i <= n } decreases n - i { i = i + 1; } } HERE }",
            "prove b ==> i == n;",
            "prove i == n;",
        ),
    ];
    for (src, holds, fails) in cases {
        let with = |code: &str| verify(&format!("{small}\n{}", src.replace("HERE", code))).0.accepted;
        assert!(with(holds), "{src} {holds}");
        assert!(!with(fails), "{src} {fails}");
    }
}

/// From the review of the join: branches around loops, returns, calls and matches. Each program holds with the first text
/// in place of HERE, and not with the second.
#[test]
fn joins_around_other_statements() {
    let before = "enum E { A, B(i64), C(i64, bool) }
        fn up(x: i64) -> i64 requires { x < 100 } ensures { result > x, result <= x + 2 } { x + 1 }";
    let cases = [
        // Loops with branches in the body: invariant, measure, and what is known after an early return.
        (
            "fn f(a: [i64]) { let mut n: u64 = 0; let mut i: u64 = 0; while i < a.len() invariant { i <= a.len(), HERE }
             decreases a.len() - i { if a[i] > 0 { n = n + 1; } else { if a[i] < -5 { n = 0; } } i = i + 1; } }",
            "n <= i",
            "n < i || i == 0",
        ),
        (
            "fn f(mut n: u64, b: bool) { while n > 0 decreases n { if n > 5 { if b { n = n - 5; } else { n = n - 1; } }
             else { HERE } } }",
            "n = n - 1;",
            "if b { n = n - 1; }",
        ),
        (
            "fn f(a: [i64]) -> bool ensures { result == (exists k in 0..a.len(): a[k] == 0) } { let mut i: u64 = 0;
             while i < a.len() invariant { i <= a.len(), forall k in 0..i: a[k] != 0 } decreases a.len() - i
             { if a[i] == 0 { return true; } else { i = i + 1; } } HERE }",
            "false",
            "true",
        ),
        ("fn f(b: bool, i: i64) { while i < 3 { if b { return; } else { return; } } HERE }", "prove i >= 3;", "prove i > 3;"),
        // The loop has names of its own on one side only.
        (
            "fn f(n: u8, b: bool) { let mut i: u8 = 0; let mut j: u8 = 0;
             if b { while i < n invariant { i <= n } { i = i + 1; } } else { while j < n invariant { j <= n } { j = j + 1; } } HERE }",
            "prove i + j == n;",
            "prove i == n || j == 0 && n == 0;",
        ),
        // Calls on both sides, and recursion.
        (
            "fn f(x: i64, b: bool) requires { x < 90 } { let mut y = x; let mut z = x; if b { } else { y = up(x); z = up(x); } HERE }",
            "prove b ==> y == z;",
            "prove !b ==> y == z;",
        ),
        (
            "fn f(x: i64, b: bool) requires { x < 90 } { let mut y = x; if b { y = up(y); y = up(y); } else { y = up(y); } HERE }",
            "prove y <= x + 4 && (!b ==> y <= x + 2);",
            "prove y <= x + 3;",
        ),
        (
            "fn f(n: u64, b: bool) -> u64 ensures { result <= n } decreases n
             { let mut r = n; if n > 0 { if b { r = f(n - 1, !b); } else { r = f(HERE, b); } } r }",
            "n / 2",
            "n",
        ),
        (
            "fn f(n: u64) -> u64 ensures { result == n } decreases n { let mut r: u64 = 0; if n > 0 { r = f(n - 1); HERE } r }",
            "r = r + 1;",
            "if r > 3 { r = r + 1; }",
        ),
        // Nothing comes after an `if` that always returns.
        ("fn f(b: bool) -> i64 ensures { result > HERE } { if b { return 1; } else { return 2; } }", "0", "1"),
        // Branches that aren't reached, and conditions that exclude each other.
        ("fn f(x: i64) { if x > 0 { if x < 0 { prove false; } HERE } }", "prove x >= 1;", "prove false;"),
        ("fn f(x: i64) { let mut y = 0; if x > 0 { y = 1; } if x <= 0 { y = 1; } HERE }", "prove y == 1;", "prove y == 0;"),
        ("fn f(x: i64) { let mut y = 0; if x > 0 { y = 1; } if x < 0 { y = 1; } HERE }", "prove x != 0 ==> y == 1;", "prove y == 1;"),
        ("fn f(x: i64) { let mut y = 0; if false { y = 1; } if true { y = y + 2; } HERE }", "prove y == 2;", "prove y == 3;"),
        ("fn f(b: bool) { if b { return; } else { if HERE { } else { return; } prove false; } }", "b", "!b"),
        // The condition is about the value before the branch changes it.
        ("fn f(mut x: i64) { if x > 0 { x = -5; } HERE }", "prove x <= 0;", "prove x == -5 || x < 0;"),
        ("fn f(mut b: bool, x: i64) { let mut y = x; if b { b = false; } else { b = true; y = 0; } HERE }", "prove b ==> y == 0;", "prove !b ==> y == 0;"),
        // The condition itself can fail, on either side of `&&`.
        ("fn f(a: [i64], i: u64) requires { HERE } { if a[i] > 0 { } }", "i < a.len()", "i <= a.len()"),
        ("fn f(a: [i64], i: u64) { if HERE a[i] > 0 { } }", "i < a.len() &&", "i <= a.len() &&"),
        ("fn f(x: i64) requires { x >= 0 } { if x > 0 && 9 / x > 1 { } HERE }", "prove x >= 0;", "prove x > 0;"),
        // What is claimed on one side isn't known on the other.
        ("fn f(x: i64, b: bool) requires { b ==> x > 3 } { if b { prove x > 2; } else { } HERE }", "prove b ==> x > 2;", "prove x > 2;"),
        ("fn f(x: i64) { if x > 3 { assert x > 2; } else { assert x < 4; } HERE }", "prove x > 2 || x < 4 && x <= 3;", "prove x > 2;"),
        // Arrays from both sides, of different lengths.
        (
            "fn f(n: u8, b: bool) { let mut a = [1, 2]; if b { a = [7; n]; } HERE }",
            "prove (b ==> a.len() == n) && (!b ==> a[1] == 2);",
            "prove a.len() == 2;",
        ),
        (
            "fn f(mut a: [i64], i: u64, j: u64) requires { i < a.len(), j < a.len() }
             { if a[i] > a[j] { a[i] = a[j]; } HERE }",
            "prove a[i] <= a[j] && a[j] == old(a)[j];",
            "prove a[i] < a[j];",
        ),
        // Matches, one after the other and in each other.
        (
            "fn f(e: E, x: i64) { let mut g = e; match e { E::B(v) => { if v > 0 { g = E::A; } } E::A => { return; } _ => { g = E::B(x); } }
             match g { E::A => { HERE } E::B(w) => { prove w <= 0 || w == x; } E::C(_, _) => { prove false; } } }",
            "prove match e { E::B(v) => v > 0, _ => false };",
            "prove false;",
        ),
        (
            "fn f(e: E, b: bool) { let mut r = 0; match e { E::C(v, on) => { if on { r = v; } else { return; } } E::B(v) => { r = v; } _ => {} } HERE }",
            "prove e == E::A ==> r == 0; prove match e { E::C(v, on) => on && r == v, _ => true };",
            "prove e != E::A ==> r != 0;",
        ),
    ];
    for (src, holds, fails) in cases {
        let with = |code: &str| verify(&format!("{before}\n{}", src.replace("HERE", code))).0.accepted;
        assert!(with(holds), "{src} {holds}");
        assert!(!with(fails), "{src} {fails}");
    }
}

/// The kind and the place of each obligation that fails. No theorem is about them, only messages use them.
#[test]
fn kinds_and_places() {
    let cases = [
        ("fn f(a: [i64]) { if «a[0] > 0» { } }", "bounds"),
        ("fn f(x: i64) { if «x > 0 && 1 / (x - 1) > 0» { } else { } }", "div-zero"),
        ("fn f(x: i64) { if x > 0 { } else { «assert x < 0;» } }", "assert"),
        ("fn f(x: i64) { if x > 0 { «prove x > 1;» } }", "prove"),
        ("fn f(x: i64) { «while x > 0 invariant { x > 5 }» { return; } }", "inv-entry"),
        (
            "fn f(b: bool) { let mut x = 9; «while b invariant { x > 5 }» { if x > 7 { x = x - 3; } } }",
            "inv-step",
        ),
        ("fn f(n: u64) { «while n > 0 decreases n» { } }", "decreases"),
        ("fn g(x: i64) requires { x > 0 } { } fn f(x: i64) { if x >= 0 { «g(x)»; } }", "precondition"),
        ("fn f(x: i64) -> i64 ensures { result > 0 } { if x >= 0 { «return x;» } 1 }", "postcondition"),
    ];
    for (marked, kind) in cases {
        let (start, end) = (marked.find('«').unwrap(), marked.find('»').unwrap() - '«'.len_utf8());
        let src = marked.replace(['«', '»'], "");
        let spans = troth::compile(&src).unwrap_or_else(|d| panic!("{d:?}\n{src}")).spans;
        let failed: Vec<_> = verify(&src).0.obs.into_iter().filter(|o| o.reason.is_some()).collect();
        let found: Vec<_> = failed
            .iter()
            .map(|o| {
                let span = &spans[o.ob.label as usize];
                (o.ob.kind.as_str(), &src[span.start..span.end])
            })
            .collect();
        assert_eq!(found, [(kind, &src[start..end])], "{src}");
    }
}

/// The facts of a long branch don't make a formula that is too deep for the search.
#[test]
fn long_branch() {
    let facts = "prove x == x;\n".repeat(1000);
    let src = format!(
        "fn f(x: i64, b: bool) -> i64 ensures {{ result <= 1 }}
         {{ let mut y = 0; if b {{\n{facts} y = 1; }} y }}"
    );
    assert!(verify(&src).0.accepted);
}

/// A function is only total if everything that it needs is.
#[test]
fn totality() {
    let totals = |src: &str| {
        let c = troth::compile(src).unwrap_or_else(|d| panic!("{d:?}"));
        assert_eq!(Checker::find().unwrap().well_typed(&c.tree), Ok(true));
        (0..c.tree.len()).map(|i| c.is_total(i)).collect::<Vec<_>>()
    };
    let even_odd = "fn even(n: u64) -> bool decreases n { if n == 0 { true } else { odd(n - 1) } }
         fn odd(n: u64) -> bool decreases n { if n == 0 { false } else { even(n - 1) } }
         fn user(n: u64) -> bool { even(n) }
         fn other() { }";
    assert_eq!(totals(even_odd), [true, true, true, true]);
    assert!(verify(even_odd).0.accepted);
    assert_eq!(totals(&even_odd.replace("decreases n ", "")), [false, false, false, true]);
    let loops = "fn a() { while true { } } fn b() { while false decreases 0 { a(); } }
         fn c() { while false decreases 0 { } } fn d() { c(); c(); }";
    assert_eq!(totals(loops), [false, false, true, true]);
    // A measure that stays the same or that can be negative proves nothing.
    for src in [
        "fn f(n: u64) -> u64 ensures { result == 7 } decreases n { f(n) }",
        "fn f(n: i64) -> u64 ensures { result == 7 } decreases n { if n == -9 { 7 } else { f(n / 2 - 1) } }",
        "fn f(n: u64) -> u64 ensures { result == 7 } { while n > 0 decreases n { } 7 }",
        "fn f(n: u64) decreases n { g(n); } fn g(n: u64) decreases n { f(n); }",
    ] {
        assert!(!verify(src).0.accepted, "{src}");
    }
}

/// Quantifiers inside each other and names that are bound together keep their order.
#[test]
fn order_of_names() {
    let holds = |src: &str| verify(src).0.accepted;
    let nested = |claim: &str| {
        format!(
            "fn f() {{ prove forall i in 0..1: forall j in 1..2: forall k in 2..5: exists l in 9..10: {claim}; }}"
        )
    };
    assert!(holds(&nested("i == 0 && j == 1 && 2 <= k && k < 5 && l == 9")));
    for claim in ["k <= 2", "k == 0", "i == 1", "j == 0", "l < 9"] {
        assert!(!holds(&nested(claim)), "{claim}");
    }
    let types = "struct T { x: i64, y: i64, z: i64 }";
    let literal = |claim: &str| {
        format!(
            "{types} fn f(a: i64, b: i64, c: i64) -> T ensures {{ {claim} }} {{ T {{ y: b, z: c, x: a }} }}"
        )
    };
    assert!(holds(&literal("result.x == a, result.y == b, result.z == c")));
    let names =
        |claim: &str| format!("fn f(x: i64, y: i64, z: i64) {{ let (a, b, c) = (x, y, z); prove {claim}; }}");
    assert!(holds(&names("a == x && b == y && c == z")));
    for (a, b) in [("x", "b"), ("x", "c"), ("y", "a"), ("y", "c"), ("z", "a"), ("z", "b")] {
        assert!(!holds(&literal(&format!("result.{a} == {b}"))), "{a} {b}");
    }
    for claim in ["a == y", "a == z", "b == x", "b == z", "c == x", "c == y"] {
        assert!(!holds(&names(claim)), "{claim}");
    }
}

/// Each of these has the opposite truth value if it is grouped the other way.
#[test]
fn grouping_in_specifications() {
    let holds = |claim: &str| verify(&format!("fn f() {{ prove {claim}; }}")).0.accepted;
    for claim in [
        "false ==> false ==> false",
        "false && true ==> false",
        "forall k in 0..0: true ==> false",
        "true || true && false",
        "!(exists k in 0..1: k == 0 && false)",
        "10 - 4 - 3 == 3",
        "1 + 2 * 3 == 7",
        "100 / 10 / 5 == 2",
        "7 % 4 * 2 == 6",
    ] {
        assert!(holds(claim), "{claim}");
    }
    for claim in ["true || true ==> false", "(false ==> false) ==> false", "10 - (4 - 3) == 3"] {
        assert!(!holds(claim), "{claim}");
    }
}

/// The bounds of each store must not repeat all stores before it, or this would grow eightfold.
#[test]
fn obligations_of_stores_in_a_row_stay_small() {
    let size = |n: usize| {
        let src =
            format!("fn f(x: i64) -> [i64] ensures {{ result.len() == {n} }} {{ [{}] }}", "x, ".repeat(n));
        let obs = Checker::find().unwrap().obligations(&troth::compile(&src).ok().unwrap().tree).unwrap();
        let text = |ob: &troth_core::Ob| {
            ob.hyps.iter().chain([&ob.goal]).map(|p| p.to_string().len()).sum::<usize>()
        };
        obs.iter().map(text).sum::<usize>()
    };
    assert!(size(100) < 5 * size(50));
}

/// That all indices in a clause are inside of arrays is one claim, which has thousands of parts here.
#[test]
fn long_chains_of_conditions() {
    let parts: Vec<String> = (0..25).map(|k| format!("i + {k} != 1000")).collect();
    let small = format!(
        "spec fn small(a: [u8], i: u64) -> bool {{ {} && (HERE ==> a[i] >= 0) }}",
        parts.join(" && ")
    );
    let calls: Vec<String> = (0..80).map(|i| format!("small(a, {i})")).collect();
    let src = format!("{small} fn f(a: [u8]) requires {{ {} }} {{ }}", calls.join(" && "));
    holds_and_fails("", &[(&src, "i < a.len()", "i <= a.len()")]);
}

/// Values that depend on the same condition have two cases together, not one for each combination.
#[test]
fn the_same_condition_is_decided_once() {
    let calls = |f: &str, n: usize| (0..n).fold("n".to_string(), |x, _| format!("{f}(c, {x})"));
    let functions = "enum E { A, B(i64), C }
        spec fn w(c: bool, n: i64) -> i64 { if c { n } else { n + 1 } }
        spec fn v(c: E, n: i64) -> i64 { match c { E::A => n, E::B(k) => if k < 0 { n } else { n + k }, E::C => n + 2 } }";
    let programs = [("bool", calls("w", 10), 2), ("E", calls("v", 5), 4)].map(|(ty, sum, cases)| {
        let src = format!("fn f(c: {ty}, n: i64) ensures {{ n HERE {sum} }} {{ }}");
        let compiled = troth::compile(&format!("{functions} {}", src.replace("HERE", "<="))).unwrap();
        let obs = Checker::find().unwrap().obligations(&compiled.tree).unwrap();
        assert_eq!(obs.len(), cases, "{ty}");
        src
    });
    holds_and_fails(functions, &programs.each_ref().map(|src| (&src[..], "<=", "<")));
    // Also a condition around the formula with the value.
    let src = format!(
        "{functions} fn f(c: bool, n: i64) ensures {{ if c {{ n <= w(c, n) }} else {{ n < w(c, n) }} }} {{ }}"
    );
    let (report, _) = verify(&src);
    assert!(report.accepted && report.obs.len() == 2);
}

/// Programs that verified before branches were joined, and then didn't for a while.
#[test]
fn proofs_that_joins_lost() {
    for name in ["products", "one_if", "machine13"] {
        let path = format!("{}/../../research/reviews/joins/{name}.troth", env!("CARGO_MANIFEST_DIR"));
        let src = std::fs::read_to_string(path).unwrap();
        assert!(verify(&src).0.accepted, "{name}");
        for (from, to) in
            [("result == x * x ", "result == x * x + 1 "), ("result == w * h ", "result == w * w ")]
        {
            if name == "products" {
                assert!(src.contains(from));
                assert!(!verify(&src.replace(from, to)).0.accepted, "{name} is accepted with `{to}`");
            }
        }
    }
    // A condition that is a negation, and known to hold.
    let src = "fn f(a: i64, x: i8, on: bool)
        requires { on ==> a == x, !on ==> a == 0 - x, on } { prove a * a == x * x; }";
    assert!(verify(src).0.accepted);
    assert!(!verify(&src.replace("prove a * a", "prove a * a + 1")).0.accepted);
}

/// The fields of a variant keep their order in values and patterns, in code and in specifications. The differential
/// test can't see a mistake that the parser or the type checker makes, or one in a `prove`.
#[test]
fn order_of_fields() {
    let holds = |src: &str| verify(src).0.accepted;
    for n in 3..=5 {
        let list = |name: &str| (0..n).map(|i| format!("{name}{i}")).collect::<Vec<_>>().join(", ");
        let types = vec!["i64"; n].join(", ");
        let params = (0..n).map(|i| format!("p{i}: i64")).collect::<Vec<_>>().join(", ");
        let program = |body: &str| format!("enum E {{ A, V({types}) }} fn f(e: E, {params}) {body}");
        let (new, pattern) = (format!("E::V({})", list("p")), format!("E::V({})", list("x")));
        let places = [
            // A value and a pattern in code, a pattern in a specification, and a value there.
            format!("{{ match {new} {{ {pattern} => {{ prove CLAIM; }} _ => {{}} }} }}"),
            format!("{{ let v = {new}; prove match v {{ {pattern} => CLAIM, _ => false }}; }}"),
            format!(
                "requires {{ e == {new} }} {{ match e {{ {pattern} => {{ prove CLAIM; }} _ => {{}} }} }}"
            ),
            format!("{{ prove match {new} {{ {pattern} => CLAIM, _ => false }}; }}"),
        ];
        for place in places.map(|p| program(&p)) {
            let all: Vec<_> = (0..n).map(|i| format!("x{i} == p{i}")).collect();
            let right = place.replace("CLAIM", &all.join(" && "));
            assert!(holds(&right), "{right}");
            for (i, j) in (0..n).flat_map(|i| (0..n).map(move |j| (i, j))).filter(|(i, j)| i != j) {
                let wrong = place.replace("CLAIM", &format!("x{i} == p{j}"));
                assert!(!holds(&wrong), "{wrong}");
            }
        }
        // `_` has a place too.
        for i in 0..n {
            let names: Vec<_> = (0..n).map(|j| if i == j { "_".into() } else { format!("x{j}") }).collect();
            let claim: Vec<_> = (0..n).filter(|j| i != *j).map(|j| format!("x{j} == p{j}")).collect();
            let (names, claim) = (names.join(", "), claim.join(" && "));
            let code = format!("{{ match {new} {{ E::V({names}) => {{ prove {claim}; }} _ => {{}} }} }}");
            let spec = format!("{{ prove match {new} {{ E::V({names}) => {claim}, _ => false }}; }}");
            for body in [code, spec] {
                assert!(holds(&program(&body)), "{body}");
            }
        }
    }
}

/// Which variable a name in a specification is, with several `match` and quantifiers around it.
#[test]
fn names_in_nested_matches() {
    let holds = |body: &str| {
        let src = format!("enum E {{ A(i64), B(i64), C(i64) }} fn f(a: [E1], b: E, c: E, d: E, e: E) {body}");
        verify(&src.replace("[E1]", "[i64]")).0.accepted
    };
    let known = "requires { b == E::A(1), c == E::B(2), d == E::C(3), e == E::B(4) }";
    let nested = |claim: &str| {
        let arms = |variant, x, inner: String| format!("{{ E::{variant}({x}) => {inner}, _ => false }}");
        let e = format!("match e {}", arms("B", "s", claim.into()));
        let d = format!("match d {}", arms("C", "r", format!("forall k in 5..6: {e}")));
        let c = format!("match c {}", arms("B", "q", d));
        format!("{known} {{ prove match b {}; }}", arms("A", "p", c))
    };
    assert!(holds(&nested("p == 1 && q == 2 && r == 3 && s == 4 && k == 5")));
    for (i, x) in ["p", "q", "r", "s", "k"].iter().enumerate() {
        for j in (1..=5).filter(|j| *j != i + 1) {
            assert!(!holds(&nested(&format!("{x} == {j}"))), "{x} == {j}");
        }
    }
    // The variable of an arm is gone after it, so the next arm and the next clause can use the name again.
    let again = |claim: &str| {
        format!(
            "requires {{ match b {{ E::A(x) => x > 0, E::B(x) => x > 1, E::C(x) => x > 2 }},
                 match b {{ E::B(x) => x < 3, _ => true }} }}
             {{ match b {{ E::B(x) => {{ prove {claim}; }} _ => {{}} }} }}"
        )
    };
    assert!(holds(&again("x == 2")));
    assert!(!holds(&again("x == 3")));
    // Changing the variable of an arm changes neither the variable that it hides nor the enum.
    let hidden = |claim: &str| {
        format!(
            "{known} {{ let mut x = 9; match b {{ E::A(mut x) => {{ x = x + 1; prove x == 2 && b == E::A(1); }} _ => {{}} }}
             prove {claim}; }}"
        )
    };
    assert!(holds(&hidden("x == 9")));
    assert!(!holds(&hidden("x == 2")));
}

/// Calls and loops in every arm count for termination.
#[test]
fn totality_of_matches() {
    let arms = |call: &str, at: usize| -> String {
        (0..5).map(|i| format!("E::V{i} => {{ {} }} ", if i == at { call } else { "" })).collect()
    };
    for at in 0..5 {
        for (call, total) in [("forever();", false), ("while true { }", false), ("", true)] {
            let src = format!(
                "enum E {{ V0, V1, V2, V3, V4 }} fn f(e: E) {{ match e {{ {} }} }} fn forever() {{ while true {{ }} }}",
                arms(call, at)
            );
            let c = troth::compile(&src).unwrap_or_else(|d| panic!("{d:?}"));
            assert_eq!(c.is_total(0), total, "{src}");
            assert!(verify(&src).0.accepted, "{src}");
        }
    }
}

/// A constant is its value, also for the obligations.
#[test]
fn constants() {
    let program = |value: &str, n: &str, space: &str| {
        format!(
            "const N: u64 = {value}; const SPACE: u8 = b' ';
            fn f(a: [u8]) -> u64 requires {{ a.len() <= {n} * 2 }} ensures {{ result <= {n} }} {{
                let mut i: u64 = 0;
                while i < a.len() && i < {n} && a[i] == {space} invariant {{ i <= {n} }} decreases a.len() - i {{ i = i + 1; }}
                i / {n} * {n}
            }}"
        )
    };
    let tree = |src: &str| troth::compile(src).unwrap_or_else(|d| panic!("{d:?}\n{src}")).tree;
    let named = program("5", "N", "SPACE");
    assert!(verify(&named).0.accepted);
    assert_eq!(format!("{:?}", tree(&named)), format!("{:?}", tree(&program("5", "5", "32"))));
    assert!(
        !verify(&program("5", "N", "SPACE").replace("ensures { result <= N }", "ensures { result < N }"))
            .0
            .accepted
    );
    assert!(!verify(&program("0", "N", "SPACE")).0.accepted);
}

/// The bounds of a factor can follow from several facts together, and its value can depend on branches further back.
#[test]
fn bounds_of_factors() {
    let midpoint = "fn f(lo: u64, hi: u64) -> u64 requires { lo < hi, hi <= 65536 }
        { let mid = lo + (hi - lo) / 2; mid * mid }";
    let inline_isqrt =
        "fn isqrt(n: u64) -> u64 ensures { result * result <= n, n < (result + 1) * (result + 1) } {
        let mut lo: u64 = 0;
        let mut hi: u64 = 4294967296;
        while lo + 1 < hi invariant { lo < hi, hi <= 4294967296, lo * lo <= n, n < hi * hi } {
            let mid = lo + (hi - lo) / 2;
            if mid * mid <= n { lo = mid; } else { hi = mid; }
        }
        lo }";
    let after_two_ifs = "fn f(x: i64, p: bool, b: bool) requires { x <= 3 } {
        let mut z = x;
        if z < 3 { return; }
        if x < z { } else { if p { z = 3; } }
        prove !b ==> z * z == 9; }";
    for (src, from, to) in [
        (midpoint.to_string(), "65536", "8589934592"),
        (
            midpoint.replace("u64", "i64").replace("lo < hi", "0 <= lo, lo < hi"),
            "0 <= lo",
            "-5000000000 <= lo",
        ),
        (after_two_ifs.to_string(), "== 9", "== 6"),
        (inline_isqrt.to_string(), "n < hi * hi }", "n <= hi * hi }"),
        (
            "fn f(x: i64, m: i64) requires { m - x == 2, x <= 7, m >= 9 } { prove m * m == 81; }".into(),
            "<= 7",
            "<= 8",
        ),
    ] {
        assert!(verify(&src).0.accepted, "{src}");
        assert!(!verify(&src.replace(from, to)).0.accepted, "{src} is accepted with {to}");
    }
}

/// A row of `if`s doesn't need a case for every path, also if what they change is a factor afterwards.
#[test]
fn factors_after_many_branches() {
    let n = 30;
    let params: Vec<String> = (0..n).map(|i| format!("b{i}: bool")).collect();
    let ifs: String = (0..n).map(|i| format!("if b{i} {{ s = s + 1; }} ")).collect();
    let src = format!(
        "fn f(x: i64, {}) requires {{ 0 <= x, x <= 10 }} {{ let mut s: i64 = 0; {ifs}let q = s * x; prove q <= 300; }}",
        params.join(", ")
    );
    assert!(verify(&src).0.accepted);
    assert!(!verify(&src.replace("q <= 300", "q < 300")).0.accepted);
}

/// BENCHMARKS.md says that all of these verify.
#[test]
fn benchmark_programs() {
    let dir = format!("{}/../../benchmarks/programs", env!("CARGO_MANIFEST_DIR"));
    let mut names: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).collect();
    names.sort();
    assert!(names.len() >= 7);
    let failed = |p: &std::path::PathBuf| !verify(&std::fs::read_to_string(p).unwrap()).0.accepted;
    names.retain(failed);
    assert!(names.is_empty(), "not verified: {names:?}");
}

/// After an `if`, the obligations forget variables that nothing reads. Here something reads them, each time in another way:
/// in the next round, only in a condition, a measure, a quantifier, an index, a length or an argument, or after an inner loop.
#[test]
fn variables_that_are_read_later() {
    let src = "
        fn next_iteration(n: u64, c: bool) -> u64 requires { n < 1000 } ensures { result <= 2 * n } {
            let mut i: u64 = 0; let mut step: u64 = 1; let mut s: u64 = 0;
            while i < n invariant { step == 1 || step == 2, s <= 2 * i, i <= n } decreases n - i {
                s = s + step;
                if c { step = 2; } else { step = 1; }
                i = i + 1;
            }
            s
        }
        fn measure_only(n: u64, c: bool) {
            let mut k = n;
            while k > 0 decreases k { if c { k = k - 1; } else { k = 0; } }
        }
        fn condition_only(n: u64, c: bool) {
            let mut go = true; let mut i: u64 = 0;
            while go invariant { i <= 10, go ==> i < 10 } decreases if_go(i) { i = i + 1; if i == 10 || c { go = false; } else { go = true; } }
        }
        spec fn if_go(i: i64) -> i64 { 10 - i }
        fn in_result(c: bool) -> (i64, i64) ensures { result.0 + result.1 == 3 } {
            let mut a: i64 = 1; let mut b: i64 = 2;
            if c { a = 2; b = 1; }
            return (a, b);
        }
        fn in_quantifier(a: [i64], c: bool) requires { a.len() == 4, forall k in 0..4: a[k] == k } {
            let mut n: i64 = 0;
            if c { n = 4; } else { n = 2; }
            prove forall k in 0..n: a[k] < n;
        }
        fn after_inner_return(c: bool, d: bool) -> i64 ensures { result >= 1 } {
            let mut x: i64 = 0;
            if c { x = 1; if d { return x; } } else { x = 2; if d { return x; } }
            x
        }
        fn through_store(mut a: [i64], c: bool) -> [i64] requires { a.len() == 2 } ensures { result.len() == 2, result[0] == 7 || result[1] == 7 } {
            let mut i: u64 = 0;
            if c { i = 1; }
            a[i] = 7;
            a
        }
        fn whole_array(mut a: [i64], c: bool) -> i64 requires { a.len() == 2 } ensures { result == 5 } {
            if c { a[0] = 5; } else { a = [5, 6]; }
            a[1] = 9;
            a[0]
        }
        fn id(x: i64) -> i64 requires { x > 0 } ensures { result == x } { x }
        fn argument(c: bool) -> i64 ensures { result == 1 || result == 2 } { let mut x: i64 = 0; if c { x = 1; } else { x = 2; } id(x) }
        fn old_and_now(mut x: i64, c: bool) -> i64 requires { x < 100, x > 0 } ensures { result > old(x) } { if c { x = x + 1; } else { x = x + 2; } prove x > old(x); x }
        fn recursive(mut n: u64, c: bool) -> u64 ensures { result == 0 } decreases old(n) { if n == 0 { return 0; } if c { n = n - 1; } else { n = n / 2; } recursive(n, c) }
        fn outer_loop(c: bool) -> i64 ensures { result == 3 } {
            let mut i: i64 = 0; let mut j: i64 = 0; let mut x: i64 = 0;
            while i < 3 invariant { 0 <= i, i <= 3, x == i } decreases 3 - i {
                j = 0;
                while j < 2 invariant { 0 <= j, j <= 2, i < 3, x == i, 0 <= i } decreases 2 - j { if c { j = j + 1; } else { j = 2; } }
                if c { x = i + 1; } else { x = x + 1; }
                i = i + 1;
            }
            x
        }
        fn early(c: bool, n: i64) -> i64 requires { 0 <= n, n < 10 } ensures { result == n || result == n + 1 } {
            let mut r = n; let mut i: i64 = 0;
            while i < 5 invariant { r == n || r == n + 1, 0 <= i } decreases 5 - i {
                if c { r = n + 1; } else { r = n; }
                if i == 3 { return r; }
                i = i + 1;
            }
            r
        }
        fn condition(c: bool, d: bool) { let mut p = false; if c { p = true; } else { p = true; } if p { } else { assert false; } while !p { assert false; } }
        enum E { A(i64), B }
        fn matched(c: bool) -> i64 ensures { result == 4 } { let mut e = E::B; if c { e = E::A(4); } else { e = E::A(4); } match e { E::A(x) => x, E::B => 0 } }
        fn filled(c: bool) -> [i64] ensures { result.len() == 2 || result.len() == 3, forall k in 0..result.len(): result[k] == result.len() } { let mut n: i64 = 0; if c { n = 2; } else { n = 3; } [n; n] }
        fn only_in_index(mut a: [i64], c: bool) requires { a.len() == 2 } { let mut i: u64 = 0; if c { i = 1; } a[i] = 7; }
        fn only_length(c: bool) { let mut a = [1, 2]; if c { a = [1, 2, 3]; } a[1] = 7; }
        fn only_in_length(c: bool) { let mut n: i64 = 0; if c { n = 2; } else { n = 3; } let a = [0; n]; }
        fn only_in_assert(c: bool) { let mut x: i64 = 0; if c { x = 1; } else { x = 2; } assert x > 0; }
        fn only_its_length(c: bool) { let mut a = [1, 2]; if c { a = [1, 2, 3]; } let n = a.len(); prove n >= 2; }
        fn only_in_loop_condition(c: bool) { let mut k: i64 = 0; if c { k = 1; } else { k = 2; } while k == 0 { assert false; } }
        fn only_in_invariant(c: bool) {
            let mut k: i64 = 0; let mut i: i64 = 0;
            if c { k = 1; } else { k = 2; }
            while i < 3 invariant { i < 3 + k } { i = i + 1; }
        }
        fn only_in_measure(c: bool) {
            let mut n: i64 = 0; let mut i: i64 = 0;
            if c { n = 3; } else { n = 4; }
            while i < 3 decreases n - i { i = i + 1; }
        }
        fn only_in_loop_body(c: bool) {
            let mut k: i64 = 0; let mut i: i64 = 0;
            if c { k = 1; } else { k = 2; }
            while i < 3 { assert k > 0; i = i + 1; }
        }
    ";
    let report = verify(src).0;
    let failed: Vec<_> =
        report.obs.iter().filter(|c| c.reason.is_some()).map(|c| (c.ob.func, &c.ob.kind)).collect();
    assert!(report.accepted, "{failed:?}");
}

/// An index outside of an array gives 0 in a contract, so such a contract would say something else than it seems to.
#[test]
fn indices_in_contracts() {
    let accepted = "
        enum At { Here(u64), Nowhere }
        spec fn first(a: [u8]) -> u8 { a[0] }
        spec fn nested(a: [u8], i: u64) -> bool { i < a.len() ==> first(a) == a[i] }
        fn last(a: [u8]) -> u8 requires { a.len() > 0, a[a.len() - 1] == 7 } ensures { result == a[a.len() - 1] } { 7 }
        // The clause that guards may come after.
        fn guard_after(a: [u8], i: u64) requires { a[i] == 0, i < a.len() } { }
        fn implied(a: [u8], i: u64) ensures { i < a.len() ==> a[i] < 256 } { }
        fn either(a: [u8], i: u64) ensures { i >= a.len() || a[i] < 256 } { }
        fn chosen(a: [u8], i: u64) ensures { if i < a.len() { a[i] < 256 } else { true } } { }
        fn twice(a: [u64], i: u64) requires { i < a.len() && a[i] < a.len(), a[a[i]] == 0 } { }
        fn through(a: [u8]) requires { a.len() == 1 } ensures { nested(a, 0) } { }
        fn matched(a: [u8], p: At) requires { match p { At::Here(k) => k < a.len() && a[k] == 0, _ => true } } { }
        fn all(a: [u8]) ensures { forall i in 0..a.len(): forall j in i..a.len(): a[i] + a[j] >= 0 } { }
        spec fn always(p: At) -> bool { match p { At::Here(_) => true, At::Nowhere => true } }
        fn without_index(a: [u8], p: At) requires { a.len() == 1 } ensures {
            if a.len() == 1 { forall i in 0..2: match p { At::Here(k) => k + i >= 0, _ => true } } else { a[5] == 0 },
            if a.len() == 1 { always(p) } else { a[5] == 0 },
        } { }
        fn caller(a: [u8]) requires { a.len() == 3 } { let mut b = a; b[2] = 7; last(b); }
        fn chain(a: [u64], i: u64) ensures { i < a.len() && a[i] < a.len() && a[a[i]] == 0 ==> a[a[i]] == 0 } { }
        fn mixed(a: [u8], i: u64) ensures { (i >= a.len() || a[i] < 256) && true } { }
        fn alternatives(a: [u64], i: u64) ensures { i >= a.len() || a[i] >= a.len() || a[a[i]] >= 0 } { }
    ";
    // The same index 4096 times, which has to be proved once.
    let twice = |k| format!("spec fn s{k}(a: [u8], i: u64) -> u64 {{ s{0}(a, i) + s{0}(a, i) }}\n", k - 1);
    let again = "fn again(a: [u8], i: u64) requires { i < a.len() } ensures { s12(a, i) >= 0 } { }";
    let base = "spec fn s0(a: [u8], i: u64) -> u64 { a[i] }\n";
    let accepted = format!("{accepted}{base}{}{again}", (1..=12).map(twice).collect::<String>());
    let (report, _) = verify(&accepted);
    let failed: Vec<_> = report.obs.iter().filter(|c| c.reason.is_some()).map(|c| &c.ob).collect();
    assert!(report.accepted, "{failed:?}");

    let prelude = "enum At { Here(u64), Nowhere }
        spec fn first(a: [u8]) -> u8 { a[0] }
        spec fn positive(x: i64) -> bool { x > 0 || x <= 0 }
        spec fn second(a: [u8]) -> u8 { if first(a) == 0 { first(a) } else { a[1] } }\n";
    for wrong in [
        // Returns an index that doesn't exist.
        "fn find_zero(a: [u8]) -> u64 ensures { a[result] == 0 } { a.len() }",
        "fn negative(a: [u8]) ensures { a[-1] == 0 } { }",
        "fn denied(a: [u8]) ensures { !(a[a.len()] != 0) } { }",
        "fn assumed(a: [u8], i: u64) requires { a[i] == 0 } { }",
        "fn assumed_call(a: [u8]) requires { first(a) == 0 } { }",
        "fn call(a: [u8]) ensures { first(a) < 256 } { }",
        "fn call_twice(a: [u8], b: [u8]) requires { a.len() > 0 } ensures { first(a) + first(b) >= 0 } { }",
        "fn call_in_call(a: [u8]) requires { a.len() == 1 } ensures { second(a) < 256 } { }",
        "fn negated(a: [u8]) ensures { -a[0] <= 0 } { }",
        "fn argument(a: [u8]) ensures { positive(a[0]) } { }",
        "fn index_in_index(a: [u8], b: [u8]) requires { b.len() > 0 } ensures { first(b) == b[0 * a[0]] } { }",
        "fn some(a: [u8]) requires { a.len() > 0 } ensures { exists i in 0..a.len() + 1: a[i] >= 0 } { }",
        "fn every(a: [u8]) ensures { forall i in 0..a.len() + 1: a[i] >= 0 } { }",
        "fn bound(a: [u8]) ensures { forall i in 0..a[0]: i >= 0 } { }",
        "fn arm(a: [u8], p: At) ensures { match p { At::Here(k) => a[k] >= 0, _ => true } } { }",
        "fn value(a: [u64]) ensures { match At::Here(a[0]) { At::Here(k) => k >= 0, _ => true } } { }",
        "fn condition(a: [u8]) ensures { if a[0] == 0 { true } else { true } } { }",
        "fn implied(a: [u8]) ensures { false ==> true, a[0] == 0 ==> a[0] == 0 } { }",
        "fn or(a: [u8], i: u64) ensures { i < a.len() || a[i] == 0 } { }",
        "fn later_or(a: [u8], i: u64) ensures { true || i < a.len() || a[i] == 0, i < 0 || a[i] == 0 || true } { }",
        "fn later_and(a: [u8], i: u64) ensures { !(a[i] == 0 && i < a.len() && false) } { }",
        "fn prove_it(a: [u8]) { prove a[a.len()] == 0; }",
        "fn of_a_reference(a: &mut [u8]) requires { a.len() == 1 } ensures { final(a)[0] >= 0 } { a = [0; 0]; }",
        // Only outside when the loop ends.
        "fn in_a_loop(a: [u8]) { let mut i: u64 = 0;
            while i < a.len() invariant { i <= a.len(), a[i] >= 0 } { i = i + 1; } }",
    ] {
        assert!(!verify(&format!("{prelude}{wrong}")).0.accepted, "{wrong}");
    }
}
