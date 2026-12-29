#!/usr/bin/env python3
"""Attacks on `&mut`, written by hand.

    python3 tools/limit.py --seconds 300 4 python3 research/reviews/mut/pairs.py [NAME..]

PAIRS: a program with a true claim, which `troth prove` has to accept, and with a nearly true one, which it must not. If
the true one weren't accepted, that the other isn't would mean nothing.
ERRORS: programs that must not compile, with their code.
"""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
TROTH = os.environ.get("TROTH", f"{ROOT}/target/release/troth")

PRELUDE = """
struct S { x: i64, y: i64 }
struct T { s: S, a: [i64], n: i64 }
struct Z { }
enum E { A, B(i64), C([i64], bool) }
spec fn twice(n: i64) -> i64 { n + n }
spec fn at(a: [i64], i: i64) -> i64 { a[i] }
fn inc(x: &mut i64) -> i64 requires { x < 100 } ensures { final(x) == old(x) + 1, result == final(x) } { x = x + 1; x }
fn set(x: &mut i64, n: i64) ensures { final(x) == n } { x = n; }
fn swap(x: &mut i64, y: &mut i64) ensures { final(x) == old(y), final(y) == old(x) } { let t = x; x = y; y = t; }
fn silent(a: &mut [i64]) { }
fn drop_all(a: &mut [i64]) -> i64 ensures { final(a).len() == 0, result == 5 } { a = [0; 0]; 5 }
fn grow(a: &mut [i64]) -> u64 ensures { final(a).len() == 9, result == 8, final(a)[8] == 7 } { a = [7; 9]; 8 }
fn keep(a: &mut [i64]) requires { a.len() > 0 } ensures { final(a).len() == old(a).len(), final(a)[0] == 3 } { a[0] = 3; }
fn three(a: &mut i64, p: i64, b: &mut i64, q: i64, c: &mut i64)
    ensures { final(a) == old(b), final(b) == old(c), final(c) == p - q } { a = b; b = c; c = 0; if p > q { } c = sub(p, q); }
fn sub(p: i64, q: i64) -> i64 ensures { result == p - q } { assume_fits(p, q); p - q }
fn assume_fits(p: i64, q: i64) ensures { p - q <= 9223372036854775807, p - q >= -9223372036854775808 } {
    let mut i: i64 = 0; while !(p > -100 && p < 100 && q > -100 && q < 100) invariant { true } { i = 0; } }
fn forever(x: &mut i64) -> i64 ensures { final(x) == 1, result == 2, false } { while true invariant { true } { x = 5; } 2 }
"""

# name, program, true claim, false claim. The claims can be `requires` clauses that are and aren't enough.
PAIRS = [
    ("bounds after a silent call", "fn f(mut a: [i64], i: u64) -> i64 { if i < a.len() { silent(&mut a); if CLAIM { return a[i]; } } 0 }",
     "i < a.len()", "true"),
    ("bounds after a call that keeps the length", "fn f(mut a: [i64], i: u64) -> i64 { if i < a.len() { CLAIM(&mut a); return a[i]; } 0 }",
     "keep", "silent"),
    ("bounds after a shorter array", "fn f(mut a: [i64]) requires { a.len() > 3 } { drop_all(&mut a); prove CLAIM; }", "a.len() == 0", "a.len() > 3"),
    ("a store sees the new length", "fn f(mut a: [i64]) requires { a.len() == 9 } { a[2] = CLAIM(&mut a); }", "keepr", "drop_all"),
    ("a store in a longer array", "fn f(mut a: [i64]) requires { a.len() == 20 } { a[CLAIM] = growr(&mut a); }", "8", "9"),
    ("an index sees the old array", "fn f(mut a: [i64]) requires { a.len() > CLAIM } { let x = a[grow(&mut a)]; }", "8", "7"),
    ("the base of an index is read first", "fn f(mut a: [i64]) -> i64 requires { a.len() == 9, a[8] == 1 } ensures { CLAIM } { a[grow(&mut a)] }",
     "result == 1", "result == 7"),
    ("the index of a store is evaluated first", "fn f(mut a: [i64]) requires { a.len() == 1 } { let v = 1; a[grow(&mut a)] = v; prove CLAIM; }",
     "a.len() == 9 && a[8] == 1", "a[8] == 7"),
    ("length on the left of a call", "fn f(mut a: [i64]) -> bool requires { a.len() == 3 } ensures { CLAIM } { a.len() < grow(&mut a) + a.len() }", "result", "!result"),
    ("three nested calls", "fn f(mut x: i64) -> (i64, i64) requires { x == 1 } ensures { CLAIM } { let r = both(inc(&mut x), &mut x, inc(&mut x)); (r, x) }",
     "result == (23, 13)", "result == (23, 3)"),
    ("a field and the whole struct by value", "fn f(mut s: S) requires { s.x == 1, s.y == 2 } { let r = part(&mut s.x, s); prove CLAIM; }",
     "s.x == 3 && s.y == 2 && r == 3", "s.x == 1"),
    ("the result over the place", "fn f(mut x: i64) requires { x == 1 } { x = inct(&mut x); prove CLAIM; }", "x == 20", "x == 2"),
    ("a field result over the struct", "fn f(mut s: S) requires { s.x == 1, s.y == 2 } { s.y = inct(&mut s.x); prove CLAIM; }", "s == S { x: 2, y: 20 }", "s == S { x: 20, y: 2 }"),
    ("the struct over its field", "fn f(mut s: S) requires { s.x == 1, s.y == 2 } { s = S { y: inct(&mut s.x), x: s.x }; prove CLAIM; }",
     "s == S { x: 2, y: 20 }", "s.x == 1"),
    ("three places of one type", "fn f() { let mut a = 1; let mut b = 2; let mut c = 3; three(&mut c, 9, &mut a, 5, &mut b); prove CLAIM; }",
     "c == 1 && a == 2 && b == 4", "a == 1 && b == 2 && c == 4"),
    ("a call in `return`", "fn f(x: &mut i64) -> i64 requires { x < 9 } ensures { CLAIM } { return inc(&mut x); }",
     "result == old(x) + 1 && final(x) == result", "final(x) == old(x)"),
    ("return in a loop", """fn f(x: &mut i64, n: u8) requires { x == 0 } ensures { CLAIM } { let mut i: u8 = 0;
        while i < n && i < 9 invariant { x == i, i <= 9, i <= n } decreases n - i { if x == 3 { x = 50; return; } inc(&mut x); i = i + 1; } }""",
     "final(x) == 50 || final(x) == n || final(x) == 9", "final(x) == n || final(x) == 9"),
    ("a copy from a pattern", "fn f(mut e: E) requires { e == E::B(1) } { match e { E::B(mut v) => { set(&mut v, 7); prove v == 7; } _ => { } } prove CLAIM; }",
     "e == E::B(1)", "e == E::B(7)"),
    ("an enum that changes inside of its own match", "fn f(mut e: E) requires { e == E::B(1) } { match e { E::B(v) => { reset(&mut e); prove v == 1 && CLAIM; } _ => { } } }",
     "e == E::A", "e == E::B(1)"),
    ("old in an invariant", """fn f(x: &mut i64) requires { 0 <= x, x < 50 } ensures { final(x) >= old(x) } { let mut i = 0;
        while i < 9 invariant { CLAIM, 0 <= i, i <= 9 } decreases 9 - i { inc(&mut x); i = i + 1; } }""", "x == old(x) + i", "x == old(x)"),
    ("a loop forgets a place", "fn f(mut x: i64) requires { x == 1 } { let mut i = 0; while i < 9 invariant { CLAIM } decreases 9 - i { set(&mut x, 2); i = i + 1; } prove x == 1 || x == 2; }",
     "x == 1 || x == 2", "true"),
    ("a loop forgets a field", "fn f(mut t: T) requires { t.s.y == 1, t.n == 4 } { let mut i = 0; while i < 9 invariant { t.n == 4 } decreases 9 - i { set(&mut t.s.y, 2); i = i + 1; } prove CLAIM; }",
     "t.n == 4", "t.s.y == 1"),
    ("final in a quantifier", "fn f(a: &mut [i64]) ensures { forall k in 0..final(a).len(): CLAIM } { a = [4; 3]; }", "final(a)[k] == 4", "final(a)[k] == old(a)[k]"),
    ("old length and final array", "fn f(a: &mut [i64]) requires { a.len() == 9 } ensures { forall k in 0..CLAIM: final(a)[k] == 4 } { a = [4; 3]; }", "final(a).len()", "old(a).len()"),
    ("final in a match", "fn f(e: &mut E) ensures { match final(e) { E::B(v) => v == CLAIM, _ => false } } { e = E::B(3); }", "3", "4"),
    ("old in a match", "fn f(e: &mut E) requires { e == E::B(1) } ensures { match old(e) { E::B(v) => final(e) == CLAIM, _ => false } } { e = E::B(2); }", "E::B(v + 1)", "E::B(v)"),
    ("final in a permutation", "fn f(a: &mut [i64]) requires { a.len() == 2 } ensures { CLAIM } { let t = a[0]; a[0] = a[1]; a[1] = t; }",
     "permutation(old(a), final(a))", "permutation(old(a), final(a)) && final(a) == old(a)"),
    ("final in a spec fn", "fn f(x: &mut i64, a: &mut [i64]) requires { a.len() == 2, 0 < x, x < 100 } ensures { CLAIM } { a[1] = x; x = x + x; }",
     "final(x) == twice(old(x)) && at(final(a), 1) == old(x)", "twice(final(x)) == old(x)"),
    ("mutual recursion", """fn even(n: &mut u64, k: &mut u64) requires { n + k <= 90 } ensures { final(n) == 0, final(k) == CLAIM } decreases old(n) { if n > 0 { n = n - 1; k = k + 1; odd(&mut n, &mut k); } }
        fn odd(m: &mut u64, k: &mut u64) requires { m + k <= 90 } ensures { final(m) == 0, final(k) == old(k) + old(m) } decreases old(m) { if m > 0 { m = m - 1; k = k + 1; even(&mut m, &mut k); } }""",
     "old(k) + old(n)", "old(k)"),
    ("a measure on the changed value", "fn f(n: &mut u64) decreases CLAIM { if n > 0 { n = n - 1; f(&mut n); } }", "old(n)", "5 - old(n)"),
    ("a measure that doesn't decrease", "fn f(n: &mut u64, m: u64) decreases CLAIM { if m > 0 { n = 0; f(&mut n, m - 1); } }", "m", "old(n)"),
    ("a loop measure after a call", "fn f(mut x: i64) requires { x == 0 } { while x < 9 invariant { x <= 9 } decreases 9 - x { CLAIM(&mut x); } }", "inc", "same"),
    ("recursion with swapped places", """fn f(n: u8, a: &mut i64, b: &mut i64) ensures { CLAIM } decreases n { if n > 0 { f(n - 1, &mut b, &mut a); } }""",
     "final(a) == old(a) && final(b) == old(b)", "final(a) == old(b)"),
    ("a condition with a call", "fn f(mut x: i64) requires { x == 1 } { if inc(&mut x) == 2 && x == 2 { prove CLAIM; } else { prove false; } }", "x == 2", "x == 1"),
    ("a match on a call", "fn f(mut e: E) requires { e == E::B(1) } { match take(&mut e) { E::B(v) => { prove CLAIM; } _ => { prove false; } } }", "v == 1 && e == E::A", "e == E::B(1)"),
    ("a shadowed place in a callee", "fn g(x: &mut i64) { x = 4; let mut x = 5; x = 6; } fn f() { let mut y = 1; g(&mut y); prove CLAIM; }", "y == y", "y == 6"),
    ("a shadowed variable in a caller", "fn f() { let mut x = 1; if true { let mut x = 2; set(&mut x, 3); prove x == 3; } prove CLAIM; }", "x == 1", "x == 3"),
    ("what a callee that never returns promises", "fn f(mut x: i64) { CLAIM(&mut x); prove false; }", "forever", "inc0"),
    ("other parts stay", "fn f(mut t: T) requires { t.s.x == 1, t.n == 5, t.a.len() == 2 } { set(&mut t.s.y, 3); prove CLAIM; }", "t.s.x == 1 && t.n == 5 && t.a.len() == 2 && t.s.y == 3", "t.s.y == t.n"),
    ("two fields of nested structs", "fn f(mut t: T) requires { t.s.x == 1, t.s.y == 2, t.n == 5 } { swap(&mut t.n, &mut t.s.x); prove CLAIM; }", "t.n == 1 && t.s.x == 5 && t.s.y == 2", "t.n == 2"),
    ("a copy from before", "fn f(mut a: [i64]) requires { a.len() == 2, a[0] == 1 } { let b = a; keep(&mut a); prove CLAIM; }", "b[0] == 1 && a[0] == 3", "b == a"),
    ("requires sees the value after the arguments", "fn f(mut x: i64) requires { CLAIM } { small(&mut x, inc(&mut x)); }", "x < 9", "x < 10"),
    ("a type bound after a call", "fn g(x: &mut u8) { } fn f() { let mut x: u8 = 3; g(&mut x); prove CLAIM; }", "0 <= x && x <= 255", "x == 3"),
    ("a place without parts", "fn g(a: &mut Z, b: &mut i64) ensures { final(b) == 1, final(a) == old(a) } { b = 1; } fn f(mut z: Z) { let mut b = 0; g(&mut z, &mut b); prove CLAIM; }", "b == 1", "b == 0"),
    ("parentheses", "fn f(mut x: i64) { set(&mut (x), 3); prove CLAIM; }", "x == 3", "x == 4"),
    ("unit result and early return", "fn f(x: &mut i64, y: &mut i64) ensures { CLAIM } { if x > y { x = y; return; } y = x; }", "final(x) == final(y)", "final(x) == old(x)"),
    ("old of a parameter that a call changed", "fn f(x: &mut i64) requires { x == 1 } { set(&mut x, 9); prove CLAIM; }", "old(x) == 1 && x == 9", "old(x) == x"),
    ("a mut parameter as a place", "fn f(mut x: i64) -> i64 requires { x == 1 } ensures { CLAIM } { set(&mut x, 9); x }", "old(x) == 1 && result == 9", "result == old(x)"),
]
EXTRA = """
fn keepr(a: &mut [i64]) -> i64 ensures { final(a).len() == old(a).len() } { 1 }
fn growr(a: &mut [i64]) -> i64 ensures { final(a).len() == 9 } { a = [7; 9]; 8 }
fn both(p: i64, x: &mut i64, q: i64) -> i64 requires { x < 100, 0 <= p, p < 100, 0 <= q, q < 100 } ensures { result == p * 10 + q, final(x) == old(x) + 10 } { x = x + 10; p * 10 + q }
fn part(x: &mut i64, s: S) -> i64 requires { s.x + s.y < 100, 0 <= s.x, 0 <= s.y } ensures { final(x) == s.x + s.y, result == final(x) } { x = s.x + s.y; x }
fn inct(x: &mut i64) -> i64 requires { 0 <= x, x < 100 } ensures { final(x) == old(x) + 1, result == final(x) * 10 } { x = x + 1; x * 10 }
fn reset(e: &mut E) ensures { final(e) == E::A } { e = E::A; }
fn take(e: &mut E) -> E ensures { final(e) == E::A, result == old(e) } { let r = e; e = E::A; r }
fn same(x: &mut i64) ensures { final(x) == old(x) } { }
fn inc0(x: &mut i64) { }
fn small(x: &mut i64, n: i64) requires { x < 10, x == n } { }
"""

ERRORS = [
    ("mut-overlap", "fn f(mut x: i64) { swap(&mut x, &mut x); }"),
    ("mut-overlap", "fn g(t: &mut T, x: &mut i64) { } fn f(mut t: T) { g(&mut t, &mut t.s.x); }"),
    ("mut-overlap", "fn g(x: &mut i64, t: &mut T) { } fn f(mut t: T) { g(&mut t.s.x, &mut t); }"),
    ("mut-overlap", "fn g(s: &mut S, n: i64, x: &mut i64) { } fn f(mut t: T) { g(&mut t.s, 1, &mut t.s.y); }"),
    ("mut-overlap", "fn f(mut x: i64) { swap(&mut (x), &mut x); }"),
    ("mut-overlap", "fn g(a: &mut Z, b: &mut Z) { } fn f(mut z: Z) { g(&mut z, &mut z); }"),
    ("mut-place", "fn f(mut a: [i64]) { inc(&mut a[0]); }"),
    ("mut-place", "fn f(mut a: [i64]) { swap(&mut a[0], &mut a[1]); }"),
    ("mut-place", "fn f(x: i64) { inc(&mut x); }"),
    ("mut-place", "fn f() { inc(&mut 3); }"),
    ("mut-place", "fn f(x: i64) { inc(&mut inc(&mut x)); }"),
    ("mut-place", "fn f(mut x: i64) { inc(&mut if true { x } else { x }); }"),
    ("mut-place", "fn f(e: E) { match e { E::B(v) => { inc(&mut v); } _ => { } } }"),
    ("mut-missing", "fn f(mut x: i64) { inc(x); }"),
    ("mut-missing", "fn f(x: &mut i64) { inc(x); }"),
    ("mut-position", "fn f(mut x: i64) -> i64 { sub(&mut x, 1) }"),
    ("mut-position", "fn f(mut x: i64) { let y = &mut x; }"),
    ("mut-position", "fn f(x: &mut &mut i64) { }"),
    ("mut-position", "fn f(x: [&mut i64]) { }"),
    ("mut-position", "fn f(mut x: &mut i64) { }"),
    ("mut-position", "fn f(x: &mut i64) ensures { twice(&mut x) == 1 } { }"),
    ("mut-type", "fn f(mut x: u8) { inc(&mut x); }"),
    ("mut-type", "fn f(mut a: [u8]) { silent(&mut a); }"),
    ("bare-final", "fn f(x: &mut i64) ensures { x == 1 } { x = 1; }"),
    ("bare-final", "fn f(s: &mut S) ensures { s.x == 1 } { s.x = 1; }"),
    ("bare-final", "fn f(a: &mut [i64]) ensures { forall k in 0..a.len(): true } { }"),
    ("bare-mut-param", "fn f(x: &mut u64) decreases x { if x > 0 { x = x - 1; f(&mut x); } }"),
    ("final-not-allowed", "fn f(x: &mut i64) requires { final(x) == 1 } { }"),
    ("final-not-allowed", "fn f(x: &mut i64) { prove final(x) == 1; }"),
    ("final-not-allowed", "spec fn g(x: i64) -> i64 { final(x) }"),
    ("final-not-mut-param", "fn f(mut x: i64) ensures { final(x) == 1 } { x = 1; }"),
    ("undefined-name", "fn f(x: &mut i64) ensures { final(y) == 1 } { }"),
    ("syntax", "fn f(s: &mut S) ensures { final(s.x) == 1 } { }"),
    ("syntax", "fn f(x: &mut i64) { *x = 1; }"),
    ("syntax", "fn f(x: &i64) { }"),
    ("shadowed-param", "fn f(x: &mut i64) ensures { final(x) == 1 } { let x = 1; }"),
    ("old-not-allowed", "fn f(x: &mut i64) requires { old(x) == 1 } { }"),
    ("call-in-loop-condition", "fn f(mut x: i64) { while inc(&mut x) < 3 invariant { true } { } }"),
    ("call-in-short-circuit", "fn f(mut x: i64) { if x > 1 && inc(&mut x) < 3 { } }"),
    ("fn-in-spec", "fn f(mut x: i64) { prove inc(&mut x) == 1; }"),
    ("main-params", "fn main(x: &mut i64) { }"),
    ("wrong-arg-count", "fn f(mut x: i64) { set(&mut x); }"),
    ("old-not-mut-param", "fn f(x: &mut i64) { let x = 1; prove old(x) == 1; }"),
]


def prove(src):
    with tempfile.NamedTemporaryFile("w", suffix=".troth", delete=False) as f:
        f.write(PRELUDE + EXTRA + src)
    try:
        r = subprocess.run([TROTH, "prove", f.name], capture_output=True, text=True, timeout=120)
    finally:
        os.unlink(f.name)
    return r


def case(c):
    if len(c) == 2:
        r = prove(c[1])
        first = (r.stderr + r.stdout).splitlines()[0]
        ok = r.returncode not in (0,) and f"[{c[0]}]" in first
        return ok, c[0], first
    name, src, yes, no = c
    out = []
    for claim, want in ((yes, 0), (no, 1)):
        r = prove(src.replace("CLAIM", claim))
        if r.returncode != want:
            out.append(f"{'TRUE CLAIM NOT ACCEPTED' if want == 0 else 'FALSE CLAIM ACCEPTED'} ({r.returncode}): {claim}\n{(r.stderr + r.stdout)[:900]}")
    return not out, name, "\n".join(out)


def main(names):
    todo = PAIRS + ERRORS
    todo = [c for c in todo if not names or c[0] in names]
    bad = 0
    with ThreadPoolExecutor(4) as pool:
        for ok, name, text in pool.map(case, todo):
            bad += not ok
            if not ok or os.environ.get("VERBOSE"):
                print(f"{'ok ' if ok else 'BAD'} {name}: {text}")
    pairs = sum(len(c) == 4 for c in todo)
    print(f"{pairs} pairs, {len(todo) - pairs} errors, {bad} unexpected")
    return bad > 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
