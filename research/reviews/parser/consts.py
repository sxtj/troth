"""Constants. python3 out/consts.py TROTH
1. In each template, `@` as a constant and as its literal must give the same typed tree or the same error.
2. Every way to give something else the name of a constant, with the result that the document asks for."""
import os, subprocess, sys, tempfile
T = sys.argv[1]; d = tempfile.mkdtemp(); path = os.path.join(d, "x.troth")
def troth(cmd, src, *args):
    open(path, "w").write(src); r = subprocess.run([T, cmd, path, *args], capture_output=True, text=True, timeout=60); return r.returncode, r.stdout, r.stderr.replace(path, "")
def code(res): return "ok" if res[0] == 0 else (res[1] + res[2]).split("error[")[1].split("]")[0] if "error[" in res[1] + res[2] else f"exit {res[0]} {(res[1] + res[2])[:150]}"
INTS = {"i8": (-128, 127), "u8": (0, 255), "i16": (-2**15, 2**15 - 1), "u16": (0, 2**16 - 1), "i32": (-2**31, 2**31 - 1), "u32": (0, 2**32 - 1), "i64": (-2**63, 2**63 - 1), "u64": (0, 2**64 - 1)}
# T is the type of the constant.
SAME = """fn f(x: T) -> T { x + @ }
fn f(x: T) -> T { @ - x }
fn f(x: T) -> bool { @ < x }
fn f(x: T) -> bool { x == @ && @ != x }
fn f() -> T { @ }
fn f() -> T { let y: T = @; y }
fn f(x: T) -> T { x / @ }
fn f(x: T) -> T { x % @ }
fn f(x: T) -> T { @ / x }
fn f() -> i64 { let y: T = @; y as i64 }
fn f(a: [T]) -> [T] { let mut b = a; if a.len() > 0 { b[0] = @; } b }
fn f(x: T) -> [T] { [x, @, x] }
fn f(x: T) -> [T] { [@, x] }
fn f(x: T) -> [T] { [x; 3] }
fn f() -> [i64] { [1; @] }
fn f(a: [i64]) -> i64 { a[@] }
fn f(a: [i64]) { let mut b = a; b[@] = 1; }
fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[@], &mut a[0]); }
fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[@], &mut a[@]); }
fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[1], &mut a[@]); }
fn f(x: T) requires { x / @ == 1 } { }
fn f(x: T) requires { x % @ == 1 } { }
fn f(x: T) requires { @ / 2 == x } { }
fn f(x: T) requires { x <= @ } ensures { @ >= 0 } { }
fn f(x: T) -> T ensures { result == @ } { @ }
fn f(a: [T]) requires { a.len() > 5, a[@] == @ } { }
fn f(a: [T]) requires { forall k in @..a.len(): a[k] == @ } { }
fn f(a: [T]) requires { exists k in 0..@: a.len() == k } { }
spec fn s(x: T) -> bool { x < @ } fn f(x: T) requires { s(x), s(@) } { }
spec fn s(x: T) -> T { @ } fn f(x: T) requires { s(x) == @ } { }
fn f(x: T) { let mut i: T = x; while i < @ invariant { i <= @ || i >= x } decreases @ - i { i = i + 1; } }
fn f(n: T) decreases @ { }
fn f(x: T) { prove x == @ ==> @ == x; assert x != @; }
fn f() -> (T, bool) { (@, @ == @) }
struct S { a: T } fn f() -> S { S { a: @ } }
enum E { A(T) } fn f() -> E { E::A(@) }
enum E { A(T), B } fn f(e: E) -> T { match e { E::A(x) => x, E::B => @ } }
fn f(x: T) -> T { if x < @ { @ } else { x } }
fn f() { @; }
fn f() -> T { return @; }
fn g(x: T) -> T { x } fn f() -> T { g(@) }
fn g(x: T) -> T { x } fn f() -> T { g(g(@) + @) }
fn f(x: T) -> i64 { let mut i: i64 = 0; while (x, @).1 < x { i = i + 1; } i }
fn f(x: T) -> T { -x + @ }
fn f(x: T) requires { -@ < x } { }
fn f(x: T) requires { @ * x < @ * @ } { }
fn f(x: T) requires { x / (@) == 1 } { }
fn f(x: T) requires { x / (@ + 1) == 1 } { }
fn f(x: T) requires { (if @ == x { @ } else { 1 }) == 1 } { }""".split("\n")
n = bad = 0
for ty, (lo, hi) in INTS.items():
    for v in {lo, lo + 1, -1, 0, 1, 2, 7, hi - 1, hi}:
        if not lo <= v <= hi: continue
        for t in SAME:
            t = t.replace("T", ty) if "T" in t else t
            named = f"const K: {ty} = {v};\n" + t.replace("@", "K"); lit = f"const J: {ty} = {v};\n" + t.replace("@", str(v) if v >= 0 else f"({v})")
            a, b = troth("tree", named), troth("tree", lit); n += 1
            ca, cb = code(a), code(b)
            # Without a type from around it, a literal is `i64`; as a length or index any integer type will do, and the type of the constant is in the tree.
            if ca != cb or ca == "ok" and a[1] != b[1]:
                bad += 1
                key = (t, ca, cb)
                if key not in globals().setdefault("seen", set()): seen.add(key); print("OTHER", ty, v, "|", t, "|", ca, "with the name,", cb, "with the number", "" if ca != cb else "\n      " + next((x + "   <->   " + y for x, y in zip(a[1].split("("), b[1].split("(")) if x != y), "?"))
print(n, "pairs,", bad, "differ")

C = "const K: u8 = 3;\n"
NAMES = [
    ("fn f(K: u8) { }", "shadowed-const"), ("fn f(mut K: u8) { }", "shadowed-const"), ("fn f(K: &mut u8) { }", "shadowed-const"), ("spec fn s(K: u8) -> bool { true }", "shadowed-const"), ("spec fn s(K: u8) -> bool { K == 1 }", "shadowed-const"),
    ("fn f() { let K = 1; }", "shadowed-const"), ("fn f() { let mut K = 1; }", "shadowed-const"), ("fn f() { let (K, x) = (1, 2); }", "shadowed-const"), ("fn f() { let (x, mut K) = (1, 2); }", "shadowed-const"),
    ("enum E { A(i64) } fn f(e: E) { match e { E::A(K) => { } } }", "shadowed-const"), ("enum E { A(i64) } fn f(e: E) { match e { E::A(mut K) => { } } }", "shadowed-const"), ("enum E { A(i64) } spec fn s(e: E) -> bool { match e { E::A(K) => true } }", "bad"), ("enum E { A(i64) } fn f(e: E) requires { match e { E::A(K) => K == 1 } } { }", "bad"),
    ("fn f(n: i64) requires { forall K in 0..n: K == 3 } { }", "bad"), ("fn f(n: i64) { prove exists K in 0..n: K == 3; }", "bad"), ("spec fn s() -> bool { forall K in 0..1: true }", "bad"), ("fn f() { while false invariant { forall K in 0..1: true } { } }", "bad"),
    ("struct K { a: i64 }", "duplicate-name"), ("enum K { A }", "duplicate-name"), ("fn K() { }", "duplicate-name"), ("spec fn K() -> bool { true }", "duplicate-name"), ("const K: u8 = 3;", "duplicate-name"),
    ("struct S { K: i64 } fn f(s: S) -> i64 { s.K }", "ok"), ("struct S { K: i64 } fn f() -> S { S { K: 1 } }", "ok"), ("enum E { K } fn f() -> E { E::K }", "ok"), ("enum E { K(u8) } fn f() -> E { E::K(K) }", "ok"), ("enum E { K(u8) } fn f(e: E) -> u8 { match e { E::K(x) => x } }", "ok"), ("enum E { K(u8) } fn f(e: E) -> u8 { match e { E::K(K) => K } }", "bad"),
    ("fn f() { K = 1; }", "bad"), ("fn f() { K.x = 1; }", "bad"), ("fn f() { K[0] = 1; }", "bad"), ("fn g(x: &mut u8) { } fn f() { g(&mut K); }", "bad"), ("fn f() { K(); }", "bad"), ("fn f() -> K { 1 }", "bad"), ("fn f(x: K) { }", "bad"), ("fn f() { K { }; }", "bad"), ("fn f() { K::A; }", "bad"), ("fn f() { K[0]; }", "bad"), ("fn f() { K.x; }", "bad"), ("fn f() { K.0; }", "bad"), ("fn f() { K.len(); }", "bad"),
    ("fn f() ensures { old(K) == 3 } { }", "bad"), ("fn f() ensures { final(K) == 3 } { }", "bad"), ("fn f() requires { old(K) == 3 } { }", "bad"), ("fn f(mut a: u8) ensures { old(K) == a } { }", "bad"), ("enum E { A(i64) } fn f(e: E) { match e { K::A(x) => { } } }", "bad"), ("fn f() requires { K(1) } { }", "bad"),
    ("fn f() -> i64 { K }", "bad"), ("fn f(x: i64) -> bool { x == K }", "bad"), ("fn f() -> i64 { K as i64 }", "ok"), ("fn f() -> [i64] { [1, K] }", "bad"), ("fn f() -> [u8] { [1, K] }", "ok"), ("fn f() -> [u8] { let a = [1, K]; a }", "ok"), ("fn f() -> [u8] { let a = [1 + 2, K]; a }", "ok"), ("fn f() -> [u8] { let a = [K, 1]; a }", "ok"), ("fn f() -> [i64] { let a = [K, 1]; a }", "bad"), ("fn f() -> u8 { let x = K; x }", "ok"), ("fn f() -> i64 { let x = K; x }", "bad"), ("fn f() -> [u8] { let a = [K; 2]; a }", "ok"), ("fn f() -> bool { 1 == K }", "ok"), ("fn f() -> bool { 300 == K }", "bad"), ("fn f() -> bool { K + 1 < 256 }", "bad"),
    ("fn f() -> bool { K }", "bad"), ("fn f() { if K { } }", "bad"), ("fn f(x: i64) requires { x == K, K } { }", "bad"), ("fn f(x: i64) requires { x == K } { }", "ok"), ("const K2: bool = K;", "bad"), ("fn f() -> i64 { K.K }", "bad"), ("struct S { a: K }", "bad"),
    # A name that isn't defined as a constant any more after it, or before it.
    ("fn main() -> u8 { K }", "ok"), ("fn len() -> u8 { K }", "ok"),
]
OTHER = [("const main: u8 = 3; fn f() { }", "?"), ("const step: u8 = 3; fn f() -> u8 { step }", "ok"), ("const len: u64 = 3; fn f(a: [u8]) -> bool { a.len() == len }", "ok"), ("const i64: u8 = 1;", "bad"), ("const bool: bool = true;", "bad"), ("const a: u8 = 1; struct S { a: u8 } fn f(s: S) -> u8 { s.a + a }", "ok"),
    ("const N: u8 = 0; fn f(x: i64) requires { x / N == 1 } { }", "bad"), ("const N: i8 = -2; fn f(x: i64) requires { x / N == 1 } { }", "bad"), ("const N: bool = true; fn f(x: i64) requires { x / N == 1 } { }", "bad"), ("const N: u8 = 1; fn f(x: i64) requires { x / -N == 1 } { }", "bad"), ("const N: i8 = -1; fn f(x: i64) requires { x / -N == 1 } { }", "bad"),
    ("const A: u8 = 0; const B: u64 = 0; fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[A], &mut a[B]); }", "?"), ("fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[0 as u8], &mut a[0]); }", "?"), ("const A: u8 = 0; fn g(p: &mut i64, q: &mut i64) { } fn f(mut a: [i64]) { g(&mut a[A], &mut a[0]); }", "?"),
    ("const N: i64 = 170141183460469231731687303715884105727;", "bad"), ("const N: i64 = -9223372036854775809;", "bad"), ("const N: u64 = -0;", "?"), ("const N: u8 = -0x0;", "?"), ("const N: u64 = 18446744073709551616;", "bad"), ("const N: i8 = 128;", "bad"), ("const N: i8 = -129;", "bad"), ("const N: i8 = b'~';", "ok"), ("const N: i8 = -b'~';", "ok"), ("const N: bool = 1;", "bad"), ("const N: u8 = true;", "bad"), ("const N: bool = b'a';", "bad"), ("const N: X = 1;", "bad"), ("struct X { } const N: X = 1;", "bad"), ("const N: (u8, u8) = 1;", "bad"), ("const N: [u8] = 1;", "bad")]
bad = 0
for src, want in [(C + s, w) for s, w in NAMES] + OTHER:
    got = code(troth("check", src))
    if got != want and not (want == "bad" and got != "ok" and "exit" not in got): bad += 1; print("" if want == "?" else "UNEXPECTED", want, "->", got, "|", src.replace("\n", " "))
print(len(NAMES) + len(OTHER), "uses of names,", bad, "listed")
RUN = [("const K: u8 = 3; fn main() -> u8 { -K }", "overflow"), ("const K: i8 = -128; fn main() -> i8 { -K }", "overflow"), ("const K: i8 = -128; fn main() -> i8 { K }", "-128"), ("const K: i8 = -128; fn main(x: i8) -> i8 { x - K }", "x"), ("const K: i64 = -1; fn main() -> u8 { K as u8 }", "overflow"), ("const K: u8 = 255; fn main() -> i64 { (K as i64) + 1 }", "256"), ("const K: u8 = 255; fn main() -> u8 { K + 1 }", "overflow"), ("const K: i8 = -128; fn main() -> i8 { K % -1 }", "overflow"), ("const K: i8 = -128; fn main() -> i8 { -(K) }", "overflow"), ("const K: i8 = -5; fn main() -> i8 { 7 / K }", "-1"), ("const K: i8 = -5; fn main() -> i8 { 7 % K }", "2"), ("const K: u8 = 0; fn main() -> u8 { 7 / K }", "div-zero"), ("const K: i64 = -1; fn main() -> [i64] { [1; K] }", "overflow"), ("const K: bool = false; fn main() -> bool { !K && !K }", "true"), ("const K: i64 = -1; fn main() -> i64 { 0-K }", "1"), ("const K: i64 = -1; fn main() -> i64 { - - K }", "-1"), ("const K: i64 = -9223372036854775808; fn main() -> i64 { K }", "-9223372036854775808"), ("const K: u64 = 18446744073709551615; fn main() -> u64 { K }", "18446744073709551615")]
for src, want in RUN:
    r = troth("run", src, "main", *(["1"] if "x: i8" in src else [])); out = (r[1] + r[2]).strip()
    if want == "x": want = "overflow"
    if not (out == want or want in out and not want.lstrip("-").isdigit()): print("UNEXPECTED RESULT", src, want, out)
print(len(RUN), "programs run")
