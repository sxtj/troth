#!/usr/bin/env python3
"""Pairs of programs with a contract that holds and one that nearly holds, and programs that must not compile.

    python3 tools/limit.py --seconds 180 4 python3 research/reviews/enums/pairs.py

`troth prove` must refuse every second one, and should accept every first one. Exit code 1 if it accepts a false one
or if a program compiles, or fails to compile, against what is expected.
"""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
TROTH = os.environ.get("TROTH", f"{ROOT}/target/debug/troth")

E = "enum E { A, B(i64), C(i64, bool), D([i64]), F(i64, i64, i64) }\n"
P = """enum One { It(i64) } enum U { X, Y, Z } enum Opt { None, Some(u8) } enum Two { L(i64), R(i64) }
enum Unit { Only } enum Hold { A(Unit), B(Unit, i64) } struct Has { u: Unit, h: Hold }
enum Nest { Leaf(E), Both(E, Opt), Pair((i64, Opt)), Rec(S) } struct S { e: E, n: i64, o: Opt }
spec fn num(e: E) -> i64 { match e { E::B(x) => x, E::C(x, _) => x, E::D(a) => a[0], E::F(x, _, _) => x, E::A => 0 } }
spec fn is_b(e: E) -> bool { match e { E::B(_) => true, _ => false } }
spec fn swap(t: Two) -> Two { match t { Two::L(x) => Two::R(x), Two::R(x) => Two::L(x) } }
spec fn get(o: Opt, d: i64) -> i64 { match o { Opt::Some(x) => x, _ => d } }
"""
# (program, what holds, what doesn't)
PAIRS = [
    # Equality of values, also of those with the same fields in another variant.
    ("fn f() { prove HOLE; }", "Two::L(1) != Two::R(1)", "Two::L(1) == Two::R(1)"),
    ("fn f() { prove HOLE; }", "Two::L(0) != Two::R(0)", "Two::L(0) == Two::R(0)"),
    ("fn f(x: i64) { prove HOLE; }", "swap(Two::L(x)) == Two::R(x)", "swap(Two::L(x)) == Two::L(x)"),
    ("fn f(t: Two) { prove HOLE; }", "swap(swap(t)) == t", "swap(t) == t"),
    ("fn f(t: Two) { prove HOLE; }", "swap(t) != t", "swap(t) == swap(swap(t))"),
    ("fn f(u: U) { prove HOLE; }", "u == U::X || u == U::Y || u == U::Z", "u == U::X || u == U::Z"),
    ("fn f(u: U, v: U) requires { u != U::X, v != U::X, u != v } { prove HOLE; }", "u == U::Y || v == U::Y", "u == U::Y"),
    ("fn f(a: One, b: One) requires { a == b } { prove HOLE; }", "match a { One::It(x) => match b { One::It(y) => x == y } }", "match a { One::It(x) => match b { One::It(y) => x < y } }"),
    ("fn f(o: Opt) { prove HOLE; }", "get(o, 7) <= 255 && get(o, 7) >= 0", "get(o, 7) < 255"),
    ("fn f(o: Opt) { prove HOLE; }", "get(o, -1) >= -1", "get(o, -1) >= 0"),
    ("fn f() { prove HOLE; }", "Opt::Some(300) != Opt::Some(44)", "Opt::Some(300) == Opt::Some(44)"),
    ("fn f(o: Opt) { prove HOLE; }", "o != Opt::Some(256)", "o != Opt::Some(255)"),
    ("fn f(a: [i64]) { prove HOLE; }", "E::A != E::A || num(E::A) == 0", "num(E::A) != 0"),
    ("fn f(e: E, g: E) requires { e == g } { prove HOLE; }", "num(e) == num(g)", "num(e) == num(g) + 1"),
    ("fn f(e: E, g: E) requires { is_b(e), is_b(g), num(e) == num(g) } { prove HOLE; }", "e == g", "e != g"),
    ("fn f(e: E, g: E) requires { num(e) == num(g), is_b(e) } { prove HOLE; }", "is_b(g) ==> e == g", "e == g"),
    ("fn f(x: i64) { let e = E::C(x, x > 0); prove HOLE; }", "e == E::C(x, true) || x <= 0", "e == E::C(x, true)"),
    ("fn f(x: i64) { let e = E::C(x, x > 0); prove HOLE; }", "e == E::C(x, x > 0)", "e == E::C(x, x >= 0)"),
    ("fn f(s: S, t: S) requires { s.e == t.e, s.n == t.n } { prove HOLE; }", "s.o == t.o ==> s == t", "s == t"),
    ("fn f(s: S) { prove HOLE; }", "s == S { n: s.n, o: s.o, e: s.e }", "s == S { n: s.n, o: Opt::None, e: s.e }"),
    # Order of fields.
    ("fn f(x: i64, y: i64, z: i64) -> E ensures { HOLE } { E::F(x, y, z) }", "result == E::F(x, y, z)", "result == E::F(y, z, x)"),
    ("fn f(x: i64, y: i64, z: i64) -> E ensures { HOLE } { E::F(x, y, z) }", "match result { E::F(_, b, _) => b == y, _ => false }", "match result { E::F(b, _, _) => b == y, _ => false }"),
    ("fn f(e: E) -> i64 ensures { HOLE } { match e { E::F(_, _, c) => c, _ => 0 } }", "match e { E::F(_, _, c) => result == c, _ => result == 0 }", "match e { E::F(_, c, _) => result == c, _ => result == 0 }"),
    ("fn f(e: E) -> E ensures { HOLE } { match e { E::F(a, b, c) => E::F(c, a, b), _ => e } }", "match e { E::F(a, b, c) => result == E::F(c, a, b), _ => result == e }", "result == e"),
    # Results of code.
    ("fn f(e: E) -> bool ensures { HOLE } { match e { E::B(_) => true, _ => false } }", "result == is_b(e)", "result != is_b(e)"),
    ("fn f(u: U) -> i64 ensures { HOLE } { match u { U::Z => 3, U::X => 1, U::Y => 2 } }", "result == match u { U::X => 1, U::Y => 2, U::Z => 3 }", "result == match u { U::X => 1, U::Y => 3, U::Z => 2 }"),
    ("fn f(u: U) -> i64 ensures { HOLE } { match u { U::Y => 5, _ => 6 } }", "result == 5 ==> u == U::Y", "result == 6 ==> u == U::X"),
    ("fn f(o: Opt) -> u8 ensures { HOLE } { match o { Opt::Some(x) => x / 2, _ => 0 } }", "result <= 127", "result <= 126"),
    ("fn f(o: Opt) -> u8 requires { HOLE } { match o { Opt::Some(x) => x + 1, _ => 0 } }", "o != Opt::Some(255)", "o != Opt::Some(254)"),
    ("fn f(o: Opt) requires { o != Opt::None } { match o { Opt::Some(_) => {} _ => { HOLE } } }", "assert false;", "} } assert false; if true { if true {"),
    ("fn f(e: E) -> i64 requires { HOLE } { match e { E::D(a) => a[2], _ => 0 } }", "match e { E::D(a) => a.len() > 2, _ => true }", "match e { E::D(a) => a.len() > 1, _ => true }"),
    ("fn f(e: E) -> i64 requires { HOLE } { match e { E::B(x) => 10 / x, _ => 0 } }", "e != E::B(0)", "e != E::B(1)"),
    ("fn f(e: E) -> i64 requires { HOLE } { match e { E::B(x) => 10 / x, _ => 0 } }", "is_b(e) ==> num(e) > 0", "num(e) != 0 || is_b(e)"),
    # Faults in the value, in fields, and in arms that run.
    ("fn f(x: i64) requires { HOLE } { match E::B(1 / x) { _ => {} } }", "x != 0", "x != 1"),
    ("fn f(x: i64) requires { HOLE } { E::F(1, 1 / x, 2); }", "x > 0", "x >= 0"),
    ("fn f(x: i64) { match E::A { E::A => {} _ => { HOLE } } }", "assert x == 1;", "} } assert x == 1; if true { if true {"),
    ("fn f(x: i64) { let e = E::B(x); match e { E::B(y) => { assert HOLE; } _ => { assert false; } } }", "y == x", "y != x"),
    # Assignments to variables of a pattern, to the matched variable, and shadowing.
    ("fn f(x: i64) requires { x < 9 } { let e = E::B(x); match e { E::B(mut y) => { y = y + 1; prove HOLE; } _ => {} } }", "e == E::B(x) && y == x + 1", "e == E::B(y)"),
    ("fn f(x: i64) { let mut e = E::B(x); match e { E::B(y) => { e = E::A; prove HOLE; } _ => {} } }", "y == x && e == E::A", "e == E::B(y)"),
    ("fn f(x: i64) { let mut y = 5; match E::B(x) { E::B(mut y) => { y = 7; } _ => {} } prove HOLE; }", "y == 5", "y == 7"),
    ("fn f(x: i64) { let mut y = 5; match E::B(x) { E::B(z) => { y = z; } _ => {} } prove HOLE; }", "y == x", "y == 5"),
    ("fn f(x: i64) { let y = 5; let z = match E::B(x) { E::B(y) => y, _ => y }; prove HOLE; }", "z == x && y == 5", "z == 5"),
    ("fn f(x: i64) { let y = 5; let z = match E::A { E::B(y) => y, _ => y }; prove HOLE; }", "z == 5", "z == x"),
    ("fn f(x: i64, y: i64) { match E::F(x, y, 3) { E::F(y, x, _) => { prove HOLE; } _ => {} } }", "x + y == y + x && (x == y || x != y)", "x == 3"),
    ("fn f(p: i64, q: i64) { let (x, y) = (p, q); match E::F(x, y, 3) { E::F(y, x, _) => { prove HOLE; } _ => {} } }", "y == p && x == q", "x == p && y == q"),
    ("fn f(p: i64) { let x = p; match Two::L(x) { Two::L(x) => { match Two::R(1) { Two::R(x) => { prove HOLE; } _ => {} } } _ => {} } }", "x == 1", "x == p"),
    ("fn f(p: i64) { match Two::L(p) { Two::L(x) => { match Two::R(1) { Two::R(x) => {} _ => {} } prove HOLE; } _ => {} } }", "x == p", "x == 1"),
    # `old` and `mut` parameters.
    ("fn f(mut e: E) -> E ensures { HOLE } { let g = e; e = E::A; g }", "result == old(e)", "result == E::A"),
    ("fn f(mut e: E) { e = E::B(1); prove HOLE; }", "e == E::B(1) && (is_b(old(e)) || old(e) != e)", "old(e) != e"),
    ("fn f(mut s: S) -> S ensures { HOLE } { s.e = E::A; s }", "result.e == E::A && result.o == old(s).o", "result.e == old(s).e"),
    ("fn f(mut o: Opt) -> i64 ensures { HOLE } { match o { Opt::Some(x) => { o = Opt::None; x as i64 } _ => -1 } }", "result == get(old(o), -1)", "result == get(old(o), 0)"),
    # Enums in structs, tuples and enums.
    ("fn f(n: Nest) -> i64 ensures { HOLE } { match n { Nest::Leaf(e) => match e { E::B(x) => x, _ => 1 }, _ => 0 } }", "n == Nest::Leaf(E::B(4)) ==> result == 4", "n == Nest::Leaf(E::B(4)) ==> result == 1"),
    ("fn f(e: E, o: Opt) { let n = Nest::Both(e, o); prove HOLE; }", "match n { Nest::Both(x, y) => x == e && y == o, _ => false }", "match n { Nest::Both(x, y) => x == e && y == Opt::None, _ => false }"),
    ("fn f(t: (i64, Opt)) { let n = Nest::Pair(t); prove HOLE; }", "match n { Nest::Pair(u) => u.0 == t.0 && u.1 == t.1, _ => false }", "match n { Nest::Pair(u) => u.0 == t.0 && u.1 != t.1, _ => false }"),
    ("fn f(s: S) { let n = Nest::Rec(s); match n { Nest::Rec(t) => { prove HOLE; } _ => { assert false; } } }", "t == s", "t.n == s.n + 1"),
    ("fn f(s: S) { let t = (s.e, s.o); let (x, y) = t; prove HOLE; }", "x == s.e && y == s.o", "x == E::A"),
    ("fn f(mut s: S) { s.o = Opt::Some(3); match s.o { Opt::Some(x) => { prove HOLE; } _ => { assert false; } } }", "x == 3", "x == 4"),
    # Quantifiers around and inside a `match`.
    ("fn f(e: E) requires { match e { E::D(a) => forall i in 0..a.len(): a[i] == i, _ => false } } { match e { E::D(a) => { if a.len() > 5 { prove HOLE; } } _ => { assert false; } } }", "a[5] == 5", "a[5] == 4"),
    ("fn f(t: Two) requires { exists i in 3..5: match t { Two::L(x) => x == i, Two::R(x) => x == 2 * i } } { prove HOLE; }", "match t { Two::L(x) => x == 3 || x == 4, Two::R(x) => x == 6 || x == 8 }", "match t { Two::L(x) => x == 3 || x == 4, Two::R(x) => x == 6 }"),
    ("fn f(t: Two, a: [i64]) requires { a.len() == 4, forall i in 0..4: a[i] > match t { Two::L(x) => x, Two::R(x) => x + i } } { prove HOLE; }", "match t { Two::L(x) => a[2] > x, Two::R(x) => a[2] > x + 2 }", "match t { Two::L(x) => a[2] > x, Two::R(x) => a[2] > x + 3 }"),
    ("fn f(o: Opt) { prove forall i in 0..9: match o { Opt::Some(x) => HOLE, _ => true }; }", "x + i >= i", "x + i > i"),
    ("fn f(t: Two) { prove forall i in 0..3: forall j in 0..2: match t { Two::L(x) => HOLE, _ => true }; }", "x + i + j <= x + 3", "x + i + j <= x + 2"),
    ("fn f(t: Two) { prove match t { Two::L(x) => forall i in 0..3: match swap(t) { Two::R(y) => HOLE, _ => false }, _ => true }; }", "x + i == y + i", "x + i == y"),
    # `match` inside terms, conditions, spec functions and connectives.
    ("fn f(t: Two) { prove HOLE; }", "(match t { Two::L(x) => x, Two::R(x) => x + 1 }) - (match t { Two::R(x) => x, Two::L(x) => x }) <= 1", "(match t { Two::L(x) => x, Two::R(x) => x + 1 }) - (match t { Two::R(x) => x, Two::L(x) => x }) <= 0"),
    ("fn f(t: Two) { prove if match t { Two::L(_) => true, _ => false } { HOLE } else { true }; }", "swap(t) != t", "t == Two::L(0)"),
    ("fn f(t: Two) { prove (match t { Two::L(_) => true, _ => false }) ==> HOLE; }", "match t { Two::R(_) => false, _ => true }", "match t { Two::R(_) => true, _ => false }"),
    ("fn f(t: Two) { prove !(match t { Two::L(x) => x > 0, _ => true }) ==> HOLE; }", "match t { Two::L(x) => x <= 0, _ => false }", "match t { Two::L(x) => x < 0, _ => false }"),
    ("fn f(a: [i64], t: Two) requires { a.len() == 2, a[0] == 5, a[1] == 6 } { prove HOLE; }", "a[match t { Two::L(_) => 0, _ => 1 }] == match t { Two::L(_) => 5, _ => 6 }", "a[match t { Two::L(_) => 0, _ => 1 }] == 5"),
    ("fn f(e: E, g: E) requires { (if is_b(e) { e } else { g }) == E::B(3) } { prove HOLE; }", "e == E::B(3) || g == E::B(3)", "e == E::B(3)"),
    # Loops with enums in the invariant.
    ("fn f(n: u8) -> Opt ensures { HOLE } { let mut o = Opt::None; let mut i: u8 = 0; while i < n invariant { i <= n, match o { Opt::None => i == 0, Opt::Some(x) => x + 1 == i } } decreases n - i { o = Opt::Some(i); i = i + 1; } o }", "match result { Opt::None => n == 0, Opt::Some(x) => x + 1 == n }", "match result { Opt::None => n == 0, Opt::Some(x) => x == n }"),
    ("fn f(n: u8) { let mut t = Two::L(0); let mut i: u8 = 0; while i < n invariant { HOLE } decreases n - i { t = match t { Two::L(x) => Two::R(x), Two::R(x) => Two::L(x) }; i = i + 1; } }", "t == Two::L(0) || t == Two::R(0)", "t == Two::L(0)"),
    ("fn f(n: u8) { let mut e = E::A; let mut i: u8 = 0; while i < n invariant { HOLE } decreases n - i { i = i + 1; e = E::B(i as i64); } }", "match e { E::A => i == 0, E::B(x) => x == i, _ => false }", "match e { E::A => i == 0, E::B(x) => x < i, _ => false }"),
    ("fn f(n: u8) -> i64 ensures { HOLE } { let mut i: u8 = 0; while i < n invariant { i <= n } decreases n - i { match Opt::Some(i) { Opt::Some(x) => { if x == 3 { return 3; } } _ => { return 9; } } i = i + 1; } 0 }", "result == 0 || result == 3", "result == 0"),
    # Early return in arms.
    ("fn f(o: Opt) -> i64 ensures { HOLE } { let x = match o { Opt::Some(x) => x, _ => { return -1; } }; x as i64 + 1 }", "result == -1 && o == Opt::None || result == get(o, 0) + 1 && o != Opt::None", "result >= 0"),
    ("fn f(o: Opt) -> i64 ensures { HOLE } { match o { Opt::Some(x) => { return x as i64; } _ => {} } -5 }", "result == get(o, -5)", "result == get(o, 0)"),
    ("fn f(o: Opt) { match o { Opt::None => { return; } _ => {} } prove HOLE; }", "o != Opt::None", "o == Opt::Some(0)"),
    ("fn f(u: U) { match u { U::X => { return; } U::Y => { return; } _ => {} } prove HOLE; }", "u == U::Z", "u == U::Y"),
    ("fn f(u: U) -> i64 ensures { HOLE } { match u { U::X => { return 1; } _ => { return 2; } } }", "result == 1 ==> u == U::X", "result == 2 ==> u == U::Y"),
    # Calls.
    ("fn g(x: i64) -> Two ensures { result == Two::L(x) || result == Two::R(x) } { if x > 0 { Two::L(x) } else { Two::R(x) } } fn f(x: i64) { match g(x) { Two::L(y) => { prove HOLE; } _ => {} } }", "x == y", "x > 0"),
    ("fn g(e: E) requires { is_b(e) } {} fn f(e: E) { match e { HOLE } }", "E::B(_) => { g(e); } _ => {}", "E::A => {} _ => { g(e); }"),
    ("fn g(e: E) requires { is_b(e) } {} fn f(x: i64) { g(HOLE); }", "E::B(x)", "E::F(x, x, x)"),
    ("fn g(o: Opt) -> Opt ensures { result != o } { match o { Opt::None => Opt::Some(1), _ => Opt::None } } fn f() { let o = g(Opt::None); prove HOLE; }", "o != Opt::None", "o == Opt::Some(1)"),
    # Recursion with a measure from an enum's field.
    ("fn f(o: One) -> i64 requires { o != One::It(-1), match o { One::It(x) => x >= 0 } } ensures { result == 0 } decreases match o { One::It(x) => x } { match o { One::It(x) => if x > 0 { f(One::It(HOLE)) } else { 0 } } }", "x - 1", "x"),
    ("fn f(n: u8, o: Opt) -> i64 ensures { result == 0 } decreases n { match o { Opt::Some(x) => if n > 0 { f(HOLE, o) } else { 0 }, _ => 0 } }", "n - 1", "n"),
    # Joined branches after a `match`, and copies of a `_` arm.
    ("fn f(u: U) { let mut n = 0; match u { U::X => { n = 1; } U::Y => { n = 2; } U::Z => { n = 3; } } prove HOLE; }", "1 <= n && n <= 3 && (n == 2 ==> u == U::Y)", "n == 2 ==> u == U::Z"),
    ("fn f(e: E) { let mut n = 0; match e { E::C(_, _) => { n = 1; } _ => { n = 2; } } prove HOLE; }", "n == 1 ==> !is_b(e)", "n == 2 ==> !is_b(e)"),
    ("fn f(e: E) { let mut n = 0; match e { E::B(x) => { n = x; } E::F(_, x, _) => { n = x; } _ => {} } prove HOLE; }", "is_b(e) ==> n == num(e)", "n == num(e)"),
    ("fn f(e: E) { let n = match e { E::B(x) => x, _ => 0 } ; let m = match e { E::B(x) => x, _ => 0 }; prove HOLE; }", "n == m", "n != m"),
    ("fn f(e: E) { let g = match e { E::A => E::B(1), E::B(_) => E::A, _ => e }; prove HOLE; }", "e == E::A ==> g == E::B(1)", "g != e"),
    ("fn f(t: Two) -> Two ensures { HOLE } { match t { Two::L(x) => Two::R(x), Two::R(x) => Two::L(x) } }", "result == swap(t)", "result == t"),
    ("fn f(e: E) -> E ensures { result == e } { match e { E::A => E::A, E::B(x) => E::B(x), E::C(x, b) => HOLE, E::D(a) => E::D(a), E::F(x, y, z) => E::F(x, y, z) } }", "E::C(x, b)", "E::C(x, !b)"),
    ("fn f(e: E) -> E ensures { result == e } { match e { E::F(x, y, z) => HOLE, _ => e } }", "E::F(x, y, z)", "E::F(x, z, y)"),
    ("fn f(e: E) -> E ensures { result == e } { match e { E::D(a) => HOLE, _ => e } }", "E::D(a)", "E::D([0; a.len()])"),
    # Arrays inside.
    ("fn f(a: [i64]) requires { a.len() > 1 } { match E::D(a) { E::D(mut b) => { b[0] = a[1]; prove HOLE; } _ => {} } }", "b[0] == a[1] && b[1] == a[1] && b.len() == a.len()", "a[0] == a[1]"),
    ("fn f(e: E, g: E) requires { e == g } { match e { E::D(a) => { match g { E::D(b) => { prove HOLE; } _ => { assert false; } } } _ => {} } }", "a == b && permutation(a, b)", "a.len() < b.len()"),
    ("fn f(a: [i64], b: [i64]) requires { HOLE } { prove a == b; }", "E::D(a) == E::D(b)", "E::D(a) != E::A && E::D(b) != E::A"),
    ("fn f(a: [i64]) { let e = E::D(a); prove HOLE; }", "num(e) == a[0]", "num(e) == a[1]"),
    # One variant, and `_` for everything.
    ("fn f(o: One) -> One ensures { HOLE } { match o { _ => o } }", "result == o", "result != o"),
    ("fn f(o: One) -> i64 ensures { HOLE } { match o { One::It(x) => x } }", "o == One::It(result)", "o == One::It(0)"),
    ("fn f(x: i64) { prove match One::It(x) { One::It(y) => HOLE }; }", "y == x", "y == 0"),
    ("fn f(e: E, x: i64) { prove match e { _ => HOLE }; }", "x == x", "x == 0"),
    ("fn f(u: Unit, v: Unit) { prove HOLE; }", "u == v && u == Unit::Only", "u != v"),
    ("fn f(u: Unit) -> Unit ensures { HOLE } { let mut v = u; match u { _ => { v = Unit::Only; } } v }", "result == u", "result != u"),
    ("fn f(h: Hold) -> i64 ensures { HOLE } { match h { Hold::A(_) => 1, Hold::B(u, n) => match u { Unit::Only => n } } }", "result != 1 ==> h == Hold::B(Unit::Only, result)", "result == 1 ==> h == Hold::A(Unit::Only)"),
    ("fn f(h: Has, u: Unit) requires { h.h == Hold::A(u) } { prove HOLE; }", "h == Has { u: u, h: Hold::A(h.u) }", "h.h == Hold::B(u, 0)"),
    ("fn g(u: Unit) -> Hold ensures { result == Hold::A(u) } { Hold::A(u) } fn f() { let h = g(Unit::Only); prove HOLE; }", "match h { Hold::A(u) => u == Unit::Only, _ => false }", "match h { Hold::B(_, _) => true, _ => false }"),
    # What isn't in the value: no fact about it may exist.
    ("fn f(e: E) requires { !is_b(e) } { prove HOLE; }", "match e { E::B(_) => false, _ => true }", "num(e) == 0"),
    ("fn f(t: Two) { match t { Two::L(x) => { prove HOLE; } _ => {} } }", "t == Two::L(x)", "x == 0"),
    # Bounds of fields.
    ("fn f(o: Opt) { match o { Opt::Some(x) => { prove HOLE; } _ => {} } }", "x <= 255", "x <= 254"),
    ("fn f(x: u8) -> u8 { match Opt::Some(x) { Opt::Some(y) => HOLE, _ => 0 } }", "y - y", "y + 1"),
]
# (error, program), after the declarations above
REJECTED = [
    ("missing-arm", "fn f(u: U) { match u { U::X => {} U::Z => {} } }"),
    ("missing-arm", "fn f(u: U) requires { match u { U::X => true, U::Z => true } } { }"),
    ("missing-arm", "fn f(u: U) { let mut i = 0; while i < 1 invariant { match u { U::X => true } } { i = i + 1; } }"),
    ("missing-arm", "spec fn g(u: U) -> bool { match u { U::Y => true } } fn f() { }"),
    ("missing-arm", "fn f(o: One) { match o { } }"),
    ("unreachable-arm", "fn f(u: U) { match u { U::X => {} U::X => {} _ => {} } }"),
    ("unreachable-arm", "fn f(u: U) { match u { _ => {} U::X => {} } }"),
    ("unreachable-arm", "fn f(u: U) requires { match u { U::X => true, U::Y => true, U::Z => true, _ => false } } { }"),
    ("unreachable-arm", "fn f(o: One) { match o { One::It(_) => {} One::It(_) => {} } }"),
    ("wrong-arg-count", "fn f(e: E) { match e { E::F(a, b) => {} _ => {} } }"),
    ("wrong-arg-count", "fn f(e: E) { match e { E::F(a, b, c, d) => {} _ => {} } }"),
    ("wrong-arg-count", "fn f(e: E) { match e { E::F => {} _ => {} } }"),
    ("wrong-arg-count", "fn f(e: E) { match e { E::A(x) => {} _ => {} } }"),
    ("wrong-arg-count", "fn f() -> E { E::F(1, 2) }"),
    ("wrong-arg-count", "fn f(e: E) requires { e == E::F(1, 2) } { }"),
    ("type-mismatch", "fn f() -> E { E::C(true, 1) }"),
    ("type-mismatch", "fn f(e: E) requires { e == E::C(1, 1) } { }"),
    ("type-mismatch", "fn f(e: E, o: Opt) requires { e == o } { }"),
    ("type-mismatch", "fn f(e: E) { match e { Opt::None => {} _ => {} } }"),
    ("type-mismatch", "fn f(e: E) -> Opt { e }"),
    ("literal-out-of-range", "fn f() -> Opt { Opt::Some(256) }"),
    ("no-such-variant", "fn f() -> Opt { Opt::Many }"),
    ("no-such-variant", "fn f(e: E) { match e { E::Q => {} _ => {} } }"),
    ("variant-as-name", "fn f(e: E) { match e { E::B(None) => {} _ => {} } }"),
    ("variant-as-name", "fn f(e: E) { match e { E::F(x, y, A) => {} _ => {} } }"),
    ("variant-as-name", "fn f(e: E) requires { match e { E::B(L) => true, _ => true } } { }"),
    ("duplicate-name", "fn f(e: E) { match e { E::F(x, y, x) => {} _ => {} } }"),
    ("duplicate-name", "fn f(e: E) { match e { E::F(_, x, x) => {} _ => {} } }"),
    ("undefined-name", "fn f(e: E) -> i64 { match e { E::F(x, y, _) => {} _ => {} } y }"),
    ("undefined-name", "fn f(e: E) -> i64 { match e { E::B(x) => x, E::A => x, _ => 0 } }"),
    ("undefined-name", "fn f(e: E) requires { match e { E::B(x) => true, _ => x > 0 } } { }"),
    ("undefined-name", "fn f(e: E) requires { match e { E::B(x) => true, _ => true }, x > 0 } { }"),
    ("undefined-name", "fn f(e: E) requires { match e { E::B(x) => true, _ => true } } { prove x > 0; }"),
    ("undefined-name", "fn f(e: E) { while match e { E::B(x) => true, _ => x } { } }"),
    ("assign-immutable", "fn f(e: E) { match e { E::B(x) => { x = 1; } _ => {} } }"),
    ("assign-immutable", "fn f(e: E) { let mut x = 1; match e { E::B(x) => { x = 1; } _ => {} } }"),
    ("assign-immutable", "fn f(e: E) { match e { E::D(a) => { a[0] = 1; } _ => {} } }"),
    ("pattern-shadows", "fn f(e: E) requires { match e { E::B(e) => true, _ => true } } { }"),
    ("pattern-shadows", "fn f(e: E) requires { match e { E::B(is_b) => true, _ => true } } { }"),
    ("pattern-shadows", "fn f(e: E) requires { match e { E::B(U) => true, _ => true } } { }"),
    ("pattern-shadows", "fn f(e: E) requires { match e { E::B(x) => match e { E::B(x) => true, _ => true }, _ => true } } { }"),
    ("pattern-shadows", "fn f(e: E) requires { forall x in 0..1: match e { E::B(x) => true, _ => true } } { }"),
    ("quantifier-shadows", "fn f(e: E) requires { match e { E::B(x) => forall x in 0..1: true, _ => true } } { }"),
    ("pattern-shadows", "fn f(e: E) { let x = 1; prove match e { E::B(x) => true, _ => true }; }"),
    ("shadowed-param", "fn f(e: E) -> i64 ensures { true } { match e { E::B(e) => e, _ => 0 } }"),
    ("bare-mut-param", "fn f(mut e: E) ensures { match e { E::A => true, _ => true } } { }"),
    ("old-not-mut-param", "fn f(mut e: E) { match e { E::B(mut x) => { prove old(x) == 0; } _ => {} } }"),
    ("spec-only", "fn f(e: E) -> bool { e == E::A }"),
    ("array-element", "fn f(a: [E]) { }"),
    ("array-element", "fn f() { let a = [E::A]; }"),
    ("array-element", "fn f() { let a = [Opt::None; 3]; }"),
    ("call-in-short-circuit", "fn g() -> E { E::A } fn f() -> bool { true && match g() { _ => true } }"),
    ("call-in-short-circuit", "fn g() -> bool { true } fn f(e: E) -> bool { true && match e { E::A => g(), _ => true } }"),
    ("call-in-loop-condition", "fn g() -> bool { true } fn f(e: E) { while match e { E::A => g(), _ => true } { } }"),
    ("complex-loop-condition", "fn f(e: E) { while match e { E::A => true, _ => false } { } }"),
    ("if-in-measure", "fn f(o: Opt) -> i64 decreases match o { Opt::Some(x) => x, _ => 0 } { f(o) }"),
    ("missing-return", "fn f(u: U) -> i64 { match u { U::X => { return 1; } U::Y => { return 2; } U::Z => {} } }"),
    ("type-mismatch", "fn f(u: U) -> i64 { match u { U::X => 1, U::Y => 2, U::Z => true } }"),
    ("type-mismatch", "fn f(u: U) { match u { U::X => 1, _ => 2 } }"),
    ("recursive-enum", "enum L { Nil, Cons(i64, L) } fn f() { }"),
    ("recursive-enum", "enum L { Nil, Cons((i64, L)) } fn f() { }"),
    ("syntax", "fn f(e: E) { match e { E::B(E::A) => {} _ => {} } }"),
    ("syntax", "fn f(e: E) { match e { E::B(1) => {} _ => {} } }"),
    ("unexpected-character", "fn f(e: E) { match e { E::A | E::B(_) => {} _ => {} } }"),
    ("syntax", "fn f(e: E) { match e { x => {} } }"),
    ("syntax", "fn f(e: E) { match e { E::B(x) if x > 0 => {} _ => {} } }"),
    ("syntax", "fn f(e: E) { match e { E::A => {} E::B(_) => 1 E::C(_, _) => {} _ => {} } }"),
]


def troth(command, text):
    fd, path = tempfile.mkstemp(suffix=".troth")
    with os.fdopen(fd, "w") as f:
        f.write(text)
    try:
        return subprocess.run([TROTH, command, path], capture_output=True, text=True, timeout=60)
    finally:
        os.unlink(path)


def pair(p):
    src, right, wrong = p
    assert src.count("HOLE") == 1, src
    out = []
    for claim, holds in ((right, True), (wrong, False)):
        text = E + P + src.replace("HOLE", claim)
        r = troth("prove", text)
        if r.returncode == 2 or "error[" in r.stderr:
            out.append(("BAD", f"{src} [{claim}]: {r.stderr[:300]}"))
        elif r.returncode == 0 and not holds:
            out.append(("BAD", f"ACCEPTED AND FALSE: {src} [{claim}]"))
        elif r.returncode and holds:
            out.append(("no proof", f"{src} [{claim}]"))
        else:
            out.append(("ok", ""))
    return out


def rejected(p):
    code, src = p
    r = troth("check", E + P + src)
    ok = r.returncode == 1 and f"error[{code}]" in r.stderr and r.stderr.count("error[") == 1
    return [("ok", "") if ok else ("BAD", f"wanted {code}: {src}: {r.stderr[:300]}")]


with ThreadPoolExecutor(6) as pool:
    results = sum(pool.map(pair, PAIRS), []) + sum(pool.map(rejected, REJECTED), [])
for what, text in results:
    if text:
        print(what, text)
print(f"{len(PAIRS)} pairs, {sum(w == 'no proof' for w, _ in results)} true ones without a proof, {len(REJECTED)} programs with errors")
sys.exit(any(w == "BAD" for w, _ in results))
