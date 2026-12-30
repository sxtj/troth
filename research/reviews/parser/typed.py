"""Texts in which everything is defined, so that `troth check` reaches the error that the document names. Written after the first run of front.py, because there
other errors came first. Prints the code for each, and where it isn't the expected one."""
import subprocess, sys, tempfile, os
T = sys.argv[1]
HEAD = "struct S { x: i64, a: [i64], s: Q } struct Q { b: i64 } enum E { V(i64), W } fn f(p: &mut i64) { } fn g(p: i64) -> i64 { p } fn h(p: &mut i64, q: &mut i64) { } fn m(p: &mut [i64], q: &mut i64) { }\n"
def fn(body, ret="", ps="mut x: i64, mut a: [i64], mut s: S, mut t: (i64, i64), c: bool, e: E"): return HEAD + f"fn k({ps}){ret} {{ {body} }}"
CASES = [
    (fn("f(&mut x);"), "ok"), (fn("f(&mut s.x);"), "ok"), (fn("f(&mut s.s.b);"), "ok"), (fn("f(&mut s.a[0]);"), "ok"), (fn("f(&mut a[g(x) as u64]);"), "ok"),
    (fn("f(&mut 1);"), "mut-place"), (fn("f(&mut g(x));"), "mut-place"), (fn("f(&mut a[0][1]);"), "mut-place"), (fn("f(&mut a[0].x);"), "mut-place"), (fn("f(&mut t.0);"), "mut-place"), (fn("f(&mut (x));"), "?"), (fn("f(&mut x + 1);"), "bad"),
    (fn("f(x);"), "mut-missing"), (fn("g(&mut x);"), "bad"), (fn("let y = E::V(&mut x);"), "mut-position"), (fn("let y = Q { b: &mut x };"), "mut-position"), (fn("let y = a[&mut x];"), "mut-position"), (fn("let y = &mut x;"), "mut-position"), (fn("let y = [&mut x];"), "mut-position"), (fn("let y = (&mut x, 1);"), "mut-position"), (fn("let y = &mut x == 1;"), "mut-position"), (fn("let y = -&mut x;"), "mut-position"), (fn("&mut x;"), "mut-position"), (fn("x = &mut x;"), "mut-position"), (fn("return &mut x;"), "mut-position"), (fn("if &mut c { }"), "mut-position"), (fn("a.len(); &mut a.len();"), "mut-position"),
    (fn("prove &mut x == 1;"), "mut-position"), (fn("m(&mut a, &mut a[0]);"), "mut-overlap"), (fn("h(&mut x, &mut x);"), "mut-overlap"), (fn("h(&mut a[0], &mut a[0]);"), "mut-overlap"), (fn("h(&mut s.x, &mut s.s.b);"), "ok"), (fn("m(&mut a, &mut x);"), "ok"),
    (fn("let y: [i64] = &mut a;"), "mut-position"), (fn("(x) = 1;"), "bad"), (fn("(x + 1) = 1;"), "bad"), (fn("g(x) = 1;"), "bad"), (fn("1 = x;"), "bad"), (fn("s.a[0] = 1;"), "ok"), (fn("t.0 = 1;"), "bad"), (fn("(a)[0] = 1;"), "bad"), (fn("(s).x = 1;"), "bad"), (fn("(s.a)[0] = 1;"), "bad"), (fn("a.len() = 1;"), "bad"), (fn("(if c { s } else { s }).x = 1;"), "bad"), (fn("[1, 2][0] = 1;"), "bad"),
    # Blocks and values.
    (fn("if c { 1 } else { 2 }", " -> i64"), "ok"), (fn("if c { 1 } else { 2 } - 1", " -> i64"), "?"), (fn("(if c { 1 } else { 2 }) - 1", " -> i64"), "ok"), (fn("if c { 1 }", " -> i64"), "bad"), (fn("if c { 1 }"), "?"), (fn("if c { 1 } x = 2;"), "?"), (fn("let y = if c { 1 };"), "bad"), (fn("let y = if c { };"), "bad"), (fn("if c { };"), "bad"), (fn("if c { x = 1; };"), "bad"), (fn("if c { } else { };"), "ok"),
    (fn("if c { x } else { 1 } == 1", " -> bool"), "?"), (fn("(if c { x } else { 1 }) == 1", " -> bool"), "ok"), (fn("match e { E::V(y) => y, E::W => 1 } + 1", " -> i64"), "?"), (fn("let y: () = if c { };"), "bad"), (fn("g(if c { 1 });"), "bad"), (fn("return if c { };"), "bad"),
    (fn("let y = t.18446744073709551616;"), "bad"), (fn("let y = t.18446744073709551615;"), "bad"), (fn("let y = x ==> c;"), "bad"), (fn("let y = c ==> c;"), "bad"), (fn("let y = forall k in 0..1: true;"), "bad"), (fn("let y = old(x);"), "bad"), (fn("let y = result;"), "bad"), (fn("let y = final(x);"), "bad"), (fn("let y = permutation(a, a);"), "bad"), (fn("while c ==> c { }"), "bad"), (fn("assert c ==> c;"), "bad"),
    (fn("prove permutation(a, a,);"), "?"), (fn("prove if c { c ==> c } else { c };"), "ok"), (fn("let y = [1, 2,]; let z = g(x,);"), "ok"),
]
d = tempfile.mkdtemp(); bad = 0
for src, want in CASES:
    p = os.path.join(d, "x.troth"); open(p, "w").write(src)
    r = subprocess.run([T, "check", p], capture_output=True, text=True); out = (r.stdout + r.stderr).strip()
    got = "ok" if r.returncode == 0 else out.split("error[")[1].split("]")[0] if "error[" in out else f"exit {r.returncode}: {out[:200]}"
    fine = got == want or want == "bad" and got != "ok" and "exit" not in got
    if not fine: bad += 1; print("" if want == "?" else "UNEXPECTED ", want, got, "|", src.split("\n")[1][len("fn k(mut x: i64, mut a: [i64], mut s: S, mut t: (i64, i64), c: bool, e: E)"):], "|", out.split(": ", 2)[-1].splitlines()[0][:150] if got != "ok" else "")
print(len(CASES), "texts,", bad, "listed")
