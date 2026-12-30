#!/usr/bin/env python3
"""Programs by hand, with `&mut a[i]` as an argument: pairs of a true and a nearly true claim, programs that must not
compile, runs with their result, and source trees that only `trothck` can refuse.

    python3 tools/limit.py --seconds 170 4 python3 research/reviews/elements/pairs.py

Expected answers were worked out from LANGUAGE_SPEC.md and SOURCE.md. Exit code 1 if anything is different.
"""
import os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
TROTH = os.environ.get("TROTH", f"{ROOT}/target/release/troth")
TROTHCK = os.environ.get("TROTHCK", f"{ROOT}/formal/.lake/build/bin/trothck")

HEAD = """
struct S { n: i64, a: [i64], b: [i64] }
fn swap(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) } { let t = x; x = y; y = t; }
fn set(x: &mut i64, n: i64) ensures { final(x) == n } { x = n; }
fn silent(x: &mut i64) { }
fn two(x: &mut i64, y: &mut i64) { }
fn get(x: &mut i64) -> i64 ensures { result == old(x), final(x) == 0 } { let r = x; x = 0; r }
fn flip(x: &mut bool) ensures { final(x) == !old(x) } { x = !x; }
fn next(i: &mut u64) -> u64 requires { i < 99 } ensures { final(i) == old(i) + 1, result == old(i) } { i = i + 1; i - 1 }
fn clear(a: &mut [i64]) -> u64 ensures { final(a).len() == 1, final(a)[0] == 7, result == 0 } { a = [7]; 0 }
fn pass(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) } { swap(&mut y, &mut x); }
"""

# Name, program, the claim that holds, the one that doesn't.
A = "fn f(a: &mut [i64], i: u64, j: u64) requires { i < a.len(), j < a.len(), i != j }"
PAIRS = [
    ("swap, final", A + " ensures { HERE } { swap(&mut a[i], &mut a[j]); }",
     "final(a)[i] == old(a)[j] && final(a)[j] == old(a)[i]", "final(a)[i] == old(a)[j] && final(a)[j] == old(a)[j]"),
    ("swap, order of the places",
     A + " ensures { HERE } { set(&mut a[i], 1); set(&mut a[j], 2); swap(&mut a[j], &mut a[i]); }",
     "final(a)[i] == 2 && final(a)[j] == 1", "final(a)[i] == 1 && final(a)[j] == 2"),
    ("swap, the others", A + " ensures { HERE } { swap(&mut a[i], &mut a[j]); }",
     "forall k in 0..old(a).len(): k != i && k != j ==> final(a)[k] == old(a)[k]",
     "forall k in 0..old(a).len(): k != i ==> final(a)[k] == old(a)[k]"),
    ("swap, permutation", A + " ensures { HERE } { swap(&mut a[i], &mut a[j]); }", "permutation(final(a), old(a))",
     "permutation(final(a), old(a)) && final(a)[i] == old(a)[i]"),
    ("swap, length", A + " ensures { HERE } { swap(&mut a[i], &mut a[j]); }", "final(a).len() == old(a).len()",
     "final(a).len() > old(a).len()"),
    ("early return after the call",
     A + " ensures { HERE } { swap(&mut a[i], &mut a[j]); if a[i] > 5 { return; } a[i] = 5; }",
     "final(a)[i] >= 5 && final(a)[j] == old(a)[i]", "final(a)[i] > 5"),
    ("different",
     "fn f(mut a: [i64], i: u64, j: u64) requires { i < a.len(), j < a.len(), HERE } { swap(&mut a[i], &mut a[j]); "
     "}",
     "i != j", "i <= j"),
    ("different, by a branch",
     "fn f(mut a: [i64], i: u64, j: u64) requires { i < a.len(), j < a.len() } { if HERE { swap(&mut a[i], &mut "
     "a[j]); } }",
     "i < j", "i <= j"),
    ("different, three",
     "fn t(x: &mut i64, y: &mut i64, z: &mut i64) { }\n"
     "fn f(mut a: [i64], i: u64, j: u64, k: u64) requires { i < a.len(), j < a.len(), k < a.len(), i != j, HERE } "
     "{ t(&mut a[i], &mut a[j], &mut a[k]); }",
     "k != j && i != k", "k != j"),
    ("different, not neighbours",
     "fn t(x: &mut i64, y: &mut i64, z: &mut i64) { }\n"
     "fn f(mut a: [i64], mut b: [i64], i: u64, j: u64) requires { i < a.len(), j < a.len(), i < b.len(), HERE } { "
     "t(&mut a[i], &mut b[i], &mut a[j]); }",
     "i != j", "true"),
    ("the same index of two arrays",
     "fn f(mut s: S, i: u64) requires { i < s.a.len(), i < HERE } { two(&mut s.a[i], &mut s.b[i]); }", "s.b.len()",
     "s.a.len()"),
    ("in bounds, second",
     "fn f(mut a: [i64], i: i64, j: i64) requires { 0 <= i, i < a.len(), i < j, HERE } { two(&mut a[i], &mut "
     "a[j]); }",
     "j < a.len()", "j <= a.len()"),
    ("in bounds, below 0",
     "fn f(mut a: [i64], i: i8, j: u64) requires { i < j, j < a.len(), HERE } { two(&mut a[i], &mut a[j]); }", "i >= 0",
     "i >= -1"),
    ("types mixed",
     "fn f(mut a: [i64], i: i8, j: u64) requires { 0 <= i, i < a.len(), j < a.len(), HERE } { two(&mut a[j], &mut "
     "a[i]); }",
     "i != j", "i != j + 1"),
    ("types mixed, cast",
     "fn f(mut a: [i64], i: i8, j: u64) requires { 0 <= i, i < a.len(), j < a.len(), HERE } { two(&mut a[i as "
     "u64], &mut a[j]); }",
     "i != j", "i >= j"),
    ("nothing is known about it",
     "fn f(mut a: [i64]) requires { a.len() == 3 } { let b = a; silent(&mut a[1]); prove HERE; }",
     "a[0] == b[0] && a[2] == b[2]", "a[1] == b[1]"),
    ("the type is known",
     "fn b(x: &mut u8) { }\n"
     "fn f(mut a: [u8]) requires { a.len() == 3 } { b(&mut a[1]); prove HERE; }",
     "a[1] <= 255", "a[1] <= 254"),
    ("in a struct", "fn f(s: &mut S, i: u64) requires { i < s.b.len() } ensures { HERE } { set(&mut s.b[i], 4); }",
     "final(s).b[i] == 4 && final(s).a == old(s).a && final(s).n == old(s).n", "final(s).b[i] == 4 && final(s).a[i] == 4"),
    ("in a struct, beside a field",
     "fn f(s: &mut S) requires { s.b.len() == 1 } ensures { HERE } { swap(&mut s.b[0], &mut s.n); }",
     "final(s).b[0] == old(s).n && final(s).n == old(s).b[0]", "final(s).b[0] == old(s).b[0]"),
    ("from a tuple",
     "fn f(t: ([i64], (i64, [i64]))) requires { t.1.1.len() == 2 } { let (a, p) = t; let (n, mut b) = p; set(&mut "
     "b[1], 4); prove HERE; }",
     "b[1] == 4 && b[0] == t.1.1[0]", "b[1] == t.1.1[1]"),
    ("two structs deep",
     "struct R { s: S, a: [i64] }\n"
     "fn f(r: &mut R) requires { r.s.a.len() == 2, r.a.len() == 2 } ensures { HERE } { swap(&mut r.a[1], &mut "
     "r.s.a[1]); }",
     "final(r).a[1] == old(r).s.a[1] && final(r).s.b == old(r).s.b", "final(r).a[1] == old(r).s.b[1]"),
    ("booleans", "fn f(a: &mut [bool], i: u64) requires { i < a.len() } ensures { HERE } { flip(&mut a[i]); }",
     "final(a)[i] == !old(a)[i]", "final(a)[i] == old(a)[i]"),
    ("passed on twice", A + " ensures { HERE } { pass(&mut a[i], &mut a[j]); }", "final(a)[i] == old(a)[j]",
     "final(a)[i] == old(a)[i]"),
    ("the element gets the result",
     "fn f(mut a: [i64]) requires { a.len() == 2, a[1] == 8 } { a[1] = get(&mut a[1]); prove HERE; }", "a[1] == 8",
     "a[1] == 0"),
    ("the index gets the result",
     "fn n(x: &mut i64) -> u64 ensures { final(x) == 3, result == 1 } { x = 3; 1 }\n"
     "fn f(mut a: [i64], mut i: u64) requires { a.len() == 2, i == 0, a[1] == 8 } { i = n(&mut a[i]); prove HERE; }",
     "i == 1 && a[0] == 3 && a[1] == 8", "a[1] == 3"),
    ("the index changes in the call",
     "fn t(x: &mut i64, i: &mut u64) ensures { final(x) == 9, final(i) == 1 } { x = 9; i = 1; }\n"
     "fn f(mut a: [i64], mut i: u64) requires { a.len() == 2, i == 0, a[1] == 8 } { t(&mut a[i], &mut i); prove "
     "HERE; }",
     "a[0] == 9 && a[1] == 8 && i == 1", "a[1] == 9"),
    ("an index with an effect",
     "fn f(mut a: [i64], mut i: u64) requires { a.len() == 4, i == 1 } { two(&mut a[next(&mut i)], &mut "
     "a[next(&mut i)]); prove HERE; }",
     "i == 3 && a[0] == old(a)[0] && a[3] == old(a)[3]", "i == 2"),
    ("an index with an effect, by value before",
     "fn f(mut a: [i64], mut i: u64) requires { a.len() == 4, i == 1 } { let b = a; setu(i, &mut a[next(&mut i)], "
     "i); prove HERE; }\n"
     "fn setu(n: u64, x: &mut i64, m: u64) requires { n < 99, m < 99 } ensures { final(x) == n * 10 + m } { x = (n "
     "* 10 + m) as i64; }",
     "a[1] == 12 && a[2] == b[2]", "a[1] == 22"),
    ("the array is replaced by an index",
     "fn f(mut a: [i64]) requires { a.len() == 9 } { set(&mut a[HERE], a[0]); prove a[0] == 7; }", "clear(&mut a)",
     "clear(&mut a) + 1"),
    ("a loop",
     "fn f(mut a: [i64]) -> [i64] ensures { result.len() == old(a).len(), HERE } {\n let n = a.len(); let mut i: "
     "u64 = 0;\n while i < n invariant { n == a.len(), i <= n, forall k in 0..i: a[k] == k } decreases n - i { "
     "set(&mut a[i], i as i64); i = i + 1; } a }",
     "forall k in 0..result.len(): result[k] == k", "forall k in 0..result.len(): result[k] == k + 1"),
    ("a loop that forgets",
     "fn f(mut a: [i64]) requires { a.len() == 3, a[0] == 5 } { let mut i: u64 = 0;\n while i < 3 invariant { "
     "a.len() == 3, i <= 3, HERE } decreases 3 - i { if i > 0 { silent(&mut a[i]); } i = i + 1; } prove a[0] == 5; "
     "}",
     "a[0] == 5", "true"),
    ("a loop with a wrong invariant",
     "fn f(mut a: [i64]) requires { a.len() == 4 } { let b = a; let mut i: u64 = 0;\n while i < 2 invariant { "
     "a.len() == 4, i <= 2, forall k in i + 2..4: a[k] == b[k], HERE } decreases 2 - i { swap(&mut a[i], &mut a[i "
     "+ 2]); i = i + 1; } }",
     "forall k in 0..i: a[k] == b[k + 2]", "forall k in 0..i: a[k] == b[k]"),
    ("the hidden variable in a loop",
     "fn f(mut a: [i64], i: u64) requires { i < 2, a.len() == 3 } { let mut n: u64 = 0;\n while n < 2 invariant { "
     "a.len() == 3, n <= 2 } decreases 2 - n { set(&mut a[n], 1); n = n + 1; } set(&mut a[HERE], 2); prove a[2] == "
     "2; }",
     "n", "i"),
    ("recursion",
     "fn f(a: &mut [i64], n: u64) requires { n <= a.len() } ensures { final(a).len() == old(a).len(), HERE,\n "
     "forall k in n..old(a).len(): final(a)[k] == old(a)[k] } decreases n { if n > 0 { set(&mut a[n - 1], 3); "
     "f(&mut a, n - 1); } }",
     "forall k in 0..n: final(a)[k] == 3", "forall k in 0..n + 1: final(a)[k] == 3"),
    ("an element of the element's function",
     "fn f(x: &mut i64, n: u64) ensures { HERE } decreases n { let mut b = [0, 1, 2]; if n > 0 { f(&mut b[n % 3], "
     "n - 1); } x = b[n % 3]; }",
     "n > 0 || final(x) == 0", "n > 0 || final(x) == 1"),
    ("a measure", "fn f(x: &mut i64, n: u64) decreases n { let mut b = [0, 1]; if n > 0 { f(&mut b[1], HERE); } }", "n - 1",
     "n"),
    ("a hidden variable",
     "fn f(mut a: [i64], i: u64) requires { a.len() == 4, i == 1 } { let b = a; let i = i + 1; let i = i + 1; if "
     "true { let i = 0; silent(&mut a[i]); } set(&mut a[i], 6); prove HERE; }",
     "a[3] == 6 && a[1] == b[1]", "a[1] == 6"),
    ("an array hides an array",
     "fn f(mut a: [i64]) requires { a.len() == 2 } { let b = a; if true { let mut a = [1, 2]; set(&mut a[0], 6); "
     "prove a[0] == 6; } prove HERE; }",
     "a == b", "a[0] == 6"),
    ("`old` in an index of a contract",
     "fn f(a: &mut [i64], mut i: u64) requires { i + 1 < a.len() } ensures { HERE } { set(&mut a[i], 5); i = i + "
     "1; set(&mut a[i], 6); }",
     "final(a)[old(i)] == 5 && final(a)[old(i) + 1] == 6", "final(a)[old(i)] == 6"),
    ("requires of the callee",
     "fn t(x: &mut i64, y: &mut i64) requires { x < y } { }\n"
     "fn f(mut a: [i64]) requires { a.len() == 2, HERE } { t(&mut a[0], &mut a[1]); }",
     "a[0] < a[1]", "a[0] <= a[1]"),
    ("requires of the callee, other order",
     "fn t(x: &mut i64, y: &mut i64) requires { x < y } { }\n"
     "fn f(mut a: [i64]) requires { a.len() == 2, HERE } { t(&mut a[1], &mut a[0]); }",
     "a[1] < a[0]", "a[0] < a[1]"),
    ("a fault in an argument",
     "fn t(x: &mut i64, n: i64) { }\n"
     "fn f(mut a: [i64], d: i64) requires { a.len() > 0, HERE } { t(&mut a[0], 1 / d); }",
     "d > 0", "d >= 0"),
    ("an index that returns",
     "fn f(mut a: [i64], c: bool) -> i64 requires { a.len() == 1 } ensures { HERE } { silent(&mut a[if c { return "
     "4; } else { 0 }]); 5 }",
     "result == 4 || !c", "result == 5"),
    ("a match in an index",
     "enum E { A, B(u64), C }\n"
     "fn f(mut a: [i64], e: E) requires { a.len() == 5 } {\n set(&mut a[match e { E::B(x) => if x < 5 { x } else { "
     "0 }, _ => 4 }], 9); prove HERE; }",
     "match e { E::B(x) => a[0] == 9 || x < 5, _ => a[4] == 9 }", "a[4] == 9"),
    ("calls in the arm of `_`",
     "enum E { A, B(u64), C, D }\n"
     "fn f(mut a: [i64], e: E) requires { a.len() == 5 } {\n match e { E::C => { set(&mut a[0], 1); } _ => { "
     "swap(&mut a[1], &mut a[2]); set(&mut a[0], 2); } } prove HERE; }",
     "match e { E::C => a[0] == 1, _ => a[0] == 2 }", "a[0] == 2"),
    ("false after the same twice",
     "fn f(mut a: [i64], i: u64) requires { i < a.len() HERE } { two(&mut a[i], &mut a[i]); prove false; }", ", i > a.len()",
     ""),
]

# Name, code, program. `None` compiles.
ERRORS = [
    ("the array and its element", "mut-overlap",
     "fn t(a: &mut [i64], x: &mut i64) { }\n"
     "fn f(mut a: [i64], i: u64) { t(&mut a, &mut a[i]); }"),
    ("the element and its array", "mut-overlap",
     "fn t(x: &mut i64, a: &mut [i64]) { }\n"
     "fn f(mut a: [i64], i: u64) { t(&mut a[i], &mut a); }"),
    ("the struct and the element", "mut-overlap",
     "fn t(s: &mut S, x: &mut i64) { }\n"
     "fn f(mut s: S) { t(&mut s, &mut s.b[0]); }"),
    ("the element and the struct", "mut-overlap",
     "fn t(x: &mut i64, s: &mut S) { }\n"
     "fn f(mut s: S) { t(&mut s.b[0], &mut s); }"),
    ("not neighbours", "mut-overlap",
     "fn t(x: &mut i64, y: &mut i64, a: &mut [i64]) { }\n"
     "fn f(mut a: [i64], mut b: [i64]) { t(&mut a[0], &mut b[0], &mut a); }"),
    ("a value between", "mut-overlap",
     "fn t(x: &mut i64, y: i64, a: &mut i64) { }\n"
     "fn f(mut a: [i64]) { t(&mut a[3], 3, &mut a[3]); }"),
    ("a struct inside", "mut-overlap",
     "struct R { n: i64, s: S }\n"
     "fn t(x: &mut S, y: &mut i64) { }\n"
     "fn f(mut r: R) { t(&mut r.s, &mut r.s.b[3]); }"),
    ("a part of a tuple", "mut-place", "fn f(mut a: (i64, [i64])) { silent(&mut a.1[3]); }"),
    ("equal literals in brackets", "mut-overlap", "fn f(mut a: [i64]) { two(&mut a[(1)], &mut a[1]); }"),
    ("equal literals below 0", "mut-overlap", "fn f(mut a: [i64]) { two(&mut a[-1], &mut a[-1]); }"),
    ("equal literals of another type", None, "fn f(mut a: [i64]) { two(&mut a[1], &mut a[1 as u8]); }"),
    ("a field of the same struct", None, "fn f(mut s: S) { two(&mut s.a[1], &mut s.n); }"),
    ("equal literals of two arrays", None, "fn f(mut s: S) { two(&mut s.a[1], &mut s.b[1]); }"),
    ("different literals", None, "fn f(mut a: [i64]) { two(&mut a[1], &mut a[2]); }"),
    ("equal variables", None, "fn f(mut a: [i64], i: u64) { two(&mut a[i], &mut a[i]); }"),
    ("the array by value", None,
     "fn t(x: &mut i64, a: [i64]) { }\n"
     "fn f(mut a: [i64]) { t(&mut a[1], a); }"),
    ("not `mut`", "mut-place", "fn f(a: [i64]) { silent(&mut a[0]); }"),
    ("an array of nobody", "mut-place", "fn f(a: [i64]) { silent(&mut [1, 2][0]); }"),
    ("of a call", "mut-place",
     "fn g() -> [i64] { [1] }\n"
     "fn f(a: [i64]) { silent(&mut g()[0]); }"),
    ("another type", "mut-type", "fn f(mut a: [u8]) { silent(&mut a[0]); }"),
    ("a larger type", "mut-type",
     "fn t(x: &mut u8) { }\n"
     "fn f(mut a: [i64]) { t(&mut a[0]); }"),
    ("a boolean is no byte", "mut-type",
     "fn t(x: &mut u8) { }\n"
     "fn f(mut a: [bool]) { t(&mut a[0]); }"),
    ("an index of the wrong type", "type-mismatch", "fn f(mut a: [i64]) { silent(&mut a[true]); }"),
    ("no `&mut`", "mut-missing", "fn f(mut a: [i64]) { silent(a[0]); }"),
    ("too much `&mut`", "mut-position",
     "fn t(x: i64) { }\n"
     "fn f(mut a: [i64]) { t(&mut a[0]); }"),
    ("in a specification", "mut-position",
     "spec fn t(x: i64) -> i64 { x }\n"
     "fn f(mut a: [i64]) { prove t(&mut a[0]) == 0; }"),
    ("an element of an integer", None, "fn f(mut a: [i64]) { silent(&mut a[a[0]]); }"),
]
def many(n, arrays=1, call=1):
    ps = ", ".join(f"p{i}: &mut i64" for i in range(n))
    vs = ", ".join(f"mut a{i}: [i64]" for i in range(arrays))
    xs = ", ".join(f"&mut a{i % arrays}[{i // arrays}]" for i in range(n))
    req = ", ".join(f"a{i}.len() == {n}" for i in range(arrays))
    return f"fn t({ps}) {{ }}\nfn f({vs}) requires {{ {req} }} {{ {f't({xs}); ' * call} }}"
ERRORS += [("32 elements", None, many(32)), ("33 elements", "list-too-long", many(33)), ("33 of 33 arrays", "list-too-long", many(33, 33)),
           ("32 of 16 arrays", None, many(32, 16))]

# Name, program with a function `f`, arguments, what `troth run` prints. A fault has the code only.
T = "fn t(x: &mut i64, n: i64, y: &mut i64) -> i64 { x = x + 100; y = y + 200; n }\n"
RUNS = [
    ("both", T + "fn f(mut a: [i64], i: i64, j: i64) -> [i64] { t(&mut a[i], 0, &mut a[j]); a }",
     [("[1,2,3] 0 2", "[101, 2, 203]"), ("[1,2,3] 2 0", "[201, 2, 103]"), ("[1,2,3] 1 1", "assert"),
      ("[1,2,3] 3 0", "bounds"), ("[1,2,3] 0 3", "bounds"), ("[1,2,3] 3 3", "bounds"), ("[1,2,3] -1 -1", "bounds"),
      ("[] 0 0", "bounds"), ("[1,2,3] 9223372036854775807 0", "bounds"),
      ("[1,2,3] 0 -9223372036854775808", "bounds")]),
    ("bounds of another array first",
     "fn t(x: &mut i64, y: &mut i64, z: &mut i64) { }\n"
     "fn f(mut a: [i64], mut b: [i64], i: u64, k: u64) { t(&mut a[i], &mut a[i], &mut b[k]); }",
     [("[1] [1] 0 0", "assert"), ("[1] [1] 0 1", "bounds"), ("[1] [1] 1 0", "bounds")]),
    ("the values fault first", T + "fn f(mut a: [i64], i: u64, d: i64) { t(&mut a[i], 1 / d, &mut a[0]); }",
     [("[1] 9 0", "div-zero"), ("[1] 0 0", "div-zero"), ("[1] 9 1", "bounds"), ("[1] 0 1", "assert")]),
    ("an index faults before a value", T + "fn f(mut a: [i64], b: [i64], d: i64) { t(&mut a[b[7]], 1 / d, &mut a[0]); }",
     [("[1] [1] 0", "bounds")]),
    ("a value faults before an index",
     "fn t(n: i64, x: &mut i64) { }\n"
     "fn f(mut a: [i64], b: [i64], d: i64) { t(1 / d, &mut a[b[7]]); }",
     [("[1] [1] 0", "div-zero"), ("[1] [1] 1", "bounds")]),
    ("an index faults before the last value",
     "fn t(x: &mut i64, n: i64) { }\n"
     "fn f(mut a: [i64], e: u64, d: i64) { t(&mut a[1 / e], 1 % d); }",
     [("[1] 0 0", "div-zero"), ("[1,2] 1 0", "div-zero"), ("[1] 1 1", "bounds")]),
    ("the array gets shorter",
     "fn c(a: &mut [i64]) -> i64 { a = [7]; 0 }\n" + T + "fn f(mut a: [i64], i: u64) -> [i64] { t(&mut a[i], c(&mut a), &mut a[0]); a }",
     [("[1,2,3] 1", "bounds"), ("[1,2,3] 0", "assert")]),
    ("the array gets longer",
     "fn c(a: &mut [i64]) -> i64 { a = [7, 8, 9]; 0 }\n" + T +
     "fn f(mut a: [i64], i: u64) -> [i64] { t(&mut a[i], c(&mut a), &mut a[0]); a }",
     [("[1] 2", "[207, 8, 109]")]),
    ("an index changes the other",
     "fn n(i: &mut i64) -> i64 { i = i + 1; i }\n" + T +
     "fn f(mut a: [i64], mut i: i64) -> ([i64], i64) { let r = t(&mut a[i], n(&mut i), &mut a[i]); (a, r * 10 + i) "
     "}",
     [("[1,2,3] 0", "([101, 202, 3], 11)"), ("[1,2,3] 2", "bounds"), ("[1,2,3] -1", "bounds")]),
    ("the place's own element is its index",
     "fn s(x: &mut i64) { x = x + 1; }\n"
     "fn f(mut a: [i64]) -> [i64] { s(&mut a[a[0]]); s(&mut a[a[0]]); a }",
     [("[0,5,6]", "[1, 6, 6]"), ("[2,5,6]", "[2, 5, 8]")]),
    ("nested",
     "fn s(x: &mut i64) -> i64 { x = x + 1; x }\n"
     "fn f(mut a: [i64]) -> [i64] { s(&mut a[s(&mut a[s(&mut a[0])])]); a }",
     [("[0,0,0]", "[1, 2, 0]"), ("[1,1,1]", "[2, 1, 3]"), ("[2,0,0]", "bounds")]),
    ("swapped names",
     "fn t(x: &mut i64, y: &mut i64, n: i64) { let t = x; x = y; y = t; if n > 0 { t2(&mut y, &mut x, n); } }\n"
     "fn t2(x: &mut i64, y: &mut i64, n: i64) { x = x * 10; t(&mut x, &mut y, n - 1); }\n"
     "fn f(mut a: [i64], n: i64) -> [i64] { t(&mut a[0], &mut a[1], n); a }",
     [("[1,2] 0", "[2, 1]"), ("[1,2] 1", "[10, 2]"), ("[1,2] 2", "[2, 100]")]),
    ("an early return in an index",
     "fn s(x: &mut i64) { x = 9; }\n"
     "fn f(a: &mut [i64], c: bool) -> i64 { a[0] = 1; s(&mut a[if c { a[0] = 2; return 4; } else { 0 }]); 5 }",
     [("[0] true", "4\nfinal(a) = [2]"), ("[0] false", "5\nfinal(a) = [9]")]),
    ("an early return in the function",
     "fn s(x: &mut i64, y: &mut i64, c: bool) { x = 1; if c { return; } y = 2; }\n"
     "fn f(a: &mut [i64], c: bool) { s(&mut a[1], &mut a[0], c); }",
     [("[0,0] true", "()\nfinal(a) = [0, 1]"), ("[0,0] false", "()\nfinal(a) = [2, 1]")]),
    ("a type with 64 bits",
     "fn s(x: &mut i64) { x = 9; }\n"
     "fn f(mut a: [i64], i: u64, j: i8) -> [i64] { two(&mut a[i], &mut a[j]); s(&mut a[i]); a }",

     [("[1,2] 18446744073709551615 0", "bounds"), ("[1,2] 1 1", "assert"), ("[1,2] 1 -1", "bounds"),
      ("[1,2] 1 0", "[1, 9]")]),
    ("a copy keeps its elements",
     "fn s(x: &mut i64) { x = 9; }\n"
     "fn f(mut a: [i64]) -> ([i64], [i64]) { let b = a; s(&mut a[0]); (a, b) }",
     [("[1,2]", "([9, 2], [1, 2])")]),
    ("a value is copied when it is its turn",
     "fn s(a: [i64], x: &mut i64, b: [i64]) -> i64 { x = 5; a[0] * 10 + b[0] }\n"
     "fn n(x: &mut i64) -> u64 { x = x + 1; 0 }\n"
     "fn f(mut a: [i64]) -> (i64, [i64]) { let r = s(a, &mut a[n(&mut a[0])], a); (r, a) }",
     [("[1]", "(12, [5])")]),
]

I = "(int 0 9)"
def tree(place, muts, code="(call 1 unit PLACE)", locals=f"(arr 0 9) (pair {I} (arr 0 9)) (sum {I} {I}) {I}"):
    """Variable 0 is an integer, 1 an array, 2 a pair with an array, 3 a sum and 4 another integer."""
    code = code.replace("PLACE", place)
    return f"""(program (fn f (params {I}) (muts) (locals {locals}) (ret unit) (req 1) (ens 1) {code})
        (fn g (params) (muts {muts}) (locals) (ret unit) (req 1) (ens 1) unit))"""
P = lambda *ps: "unit" if not ps else f"(pair {ps[0]} {P(*ps[1:])})"
E, E4 = "(elem (var 1) 0)", "(elem (var 1) 4)"
# Name, whether `trothck` can lower it, tree.
TREES = [
    ("one", True, tree(P(E), I)), ("two", True, tree(P(E, E4), f"{I} {I}")), ("one variable twice", True, tree(P(E, E), f"{I} {I}")),
    ("of a pair", True, tree(P("(elem (snd (var 2)) 0)", "(fst (var 2))"), f"{I} {I}")),
    ("array, element", False, tree(P("(var 1)", E), f"(arr 0 9) {I}")), ("element, array", False, tree(P(E, "(var 1)"), f"{I} (arr 0 9)")),
    ("pair, element", False, tree(P("(var 2)", "(elem (snd (var 2)) 0)"), f"(pair {I} (arr 0 9)) {I}")),
    ("element, pair", False, tree(P("(elem (snd (var 2)) 0)", "(var 2)"), f"{I} (pair {I} (arr 0 9))")),
    ("element, value, array", False, tree(P(E, "(var 4)", "(var 1)"), f"{I} {I} (arr 0 9)")),
    ("in a pair, array", False, tree(P(P(E, E4), "(var 1)"), f"(pair {I} (pair {I} unit)) (arr 0 9)")),
    ("in a pair", True, tree(P(P(E, E4)), f"(pair {I} (pair {I} unit))")),
    ("index, element", False, tree(P("(var 0)", E), f"{I} {I}")), ("element, index", False, tree(P(E, "(var 0)"), f"{I} {I}")),
    ("element, index of another", False, tree(P(E, E4, "(var 0)"), f"{I} {I} {I}")),
    ("another variable", True, tree(P(E, "(var 4)"), f"{I} {I}")),
    ("index is a part of a pair", False, tree(P("(elem (var 1) 2)"), I)), ("no such index", False, tree(P("(elem (var 1) 77)"), I)),
    ("no such array", False, tree(P("(elem (var 77) 0)"), I)), ("index is an array", False, tree(P("(elem (var 1) 1)"), I)),
    ("of an integer", False, tree(P("(elem (var 4) 0)"), I)), ("of an element", False, tree(P(f"(elem {E} 0)"), I)),
    ("of a tuple of places", False, tree(P("(elem (pair (var 1) unit) 0)"), I)), ("a part of an element", False, tree(P(f"(fst {E})"), I)),
    ("a part of a tuple of places", False, tree(P(f"(fst (pair {E} unit))"), I)), ("of a sum", False, tree(P("(elem (var 3) 0)"), I)),
    ("wrong range", False, tree(P(E), "(int 0 8)")), ("wider range", False, tree(P(E), "(int 0 10)")),
    ("for an array", False, tree(P(E), "(arr 0 9)")),
    ("more than parameters", False, tree(P(E, E4), I)), ("assign", False, tree("", I, f"(assign {E} 1)")),
    ("assign two", False, tree("", I, f"(assign (pair {E} {E4}) (pair 1 2))")), ("store", False, tree("", I, f"(store {E} (pair 0 1))")),
    ("case", False, tree("", I, f"(case unit (var 3) {E} (var 4) unit unit)")),
    ("not a number", False, tree(P("(elem (var 1) (var 0))"), I)),
    ("no index", False, tree(P("(elem (var 1))"), I)), ("two indices", False, tree(P("(elem (var 1) 0 0)"), I)),
    ("below 0", False, tree(P("(elem (var 1) -1)"), I)),
]


def call(command, text, *args, suffix=".troth"):
    fd, path = tempfile.mkstemp(suffix=suffix)
    with os.fdopen(fd, "w") as f:
        f.write(text)
    r = subprocess.run([*command, path, *args], capture_output=True, text=True, timeout=60)
    os.unlink(path)
    return r


def main():
    bad, n = [], 0
    def expect(ok, what):
        nonlocal n
        n += 1
        if not ok:
            bad.append(what)
    for name, src, good, wrong in PAIRS:
        for text, want in [(good, 0), (wrong, 1)]:
            r = call([TROTH, "prove"], HEAD + src.replace("HERE", text))
            expect(r.returncode == want, f"pair {name!r}, `{text}`: exit code {r.returncode}, not {want}\n{(r.stdout + r.stderr)[-900:]}")
    for name, code, src in ERRORS:
        r = call([TROTH, "check"], HEAD + src)
        found = r.stderr.split("[")[1].split("]")[0] if "error[" in r.stderr else None
        expect(found == code and (code is None) == (r.returncode == 0), f"error {name!r}: {found}, not {code}\n{r.stderr[:600]}")
    for name, src, cases in RUNS:
        for args, want in cases:
            r = call([TROTH, "run"], HEAD + src, "f", *args.split(" "))
            got = r.stdout.strip() if r.returncode == 0 else r.stderr.split("fault: ")[-1].strip()
            expect(got == want, f"run {name!r}, {args}: {got!r}, not {want!r}\n{r.stderr[:600]}")
    for name, want, text in TREES:
        r = call([TROTHCK, "types"], text, suffix=".tree")
        expect((r.returncode == 0) == want, f"tree {name!r}: exit code {r.returncode}: {(r.stdout + r.stderr)[:200]}")
        if not want:
            r = call([TROTHCK, "check"], text, os.devnull, suffix=".tree")
            expect(r.returncode not in (0, 1), f"tree {name!r}: check has exit code {r.returncode}: {(r.stdout + r.stderr)[:200]}")
    print(*bad, sep="\n---\n")
    runs = sum(len(r[2]) for r in RUNS)
    print(f"{len(PAIRS)} pairs, {len(ERRORS)} errors, {runs} runs, {len(TREES)} trees: {n} checks, {len(bad)} surprises")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
