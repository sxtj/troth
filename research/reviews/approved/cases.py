#!/usr/bin/env python3
"""Cases by hand: names, limits, the command line, JSON and evidence of `troth prove --approved` and `troth contracts`.

    TROTHCK=PATH python3 cases.py TROTH DIR [--large]

Prints each case whose answer isn't the expected one, and a few numbers. `--large` adds the slow ones, about limits. Exit code 1 if any differs.
Run it through tools/limit.py.
"""
import json, os, shutil, subprocess, sys, threading, time
import shapes

TROTH, D = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
shutil.rmtree(D, ignore_errors=True)
os.makedirs(D)
wrong, done = [], 0


def run(*args, env=None, cwd=D):
    p = subprocess.run([TROTH, *args], capture_output=True, cwd=cwd, timeout=500, env={**os.environ, **(env or {})}, stdin=subprocess.DEVNULL)
    return p.returncode, p.stdout.decode(errors="replace"), p.stderr.decode(errors="replace")


def expect(name, got, want, text=""):
    global done
    done += 1
    if got != want:
        wrong.append(f"{name}: {got!r}, and not {want!r}\n{text[:900]}")


def write(name, text):
    with open(os.path.join(D, name), "wb") as f:
        f.write(text if isinstance(text, bytes) else text.encode())
    return name


def codes(text):
    import re
    return sorted(set(re.findall(r"error\[(.*?)\]", text)))


def pair(name, new, approved, want, has=()):
    """`want` is the exit code and the error codes about the approved file."""
    write("new", new), write("approved", approved)
    code, out, err = run("prove", "new", "--approved", "approved")
    lines = [l for l in (out + err).split("\n") if l.startswith("approved:")]
    expect(name, (code, codes("\n".join(lines))), want, approved + out + err)
    for h in has:
        expect(f"{name}: says {h!r}", h in out + err, True, out + err)
    jcode, jout, _ = run("prove", "new", "--approved", "approved", "--json")
    expect(f"{name}: JSON", (jcode, bool(jout) and json.loads(jout)["status"] == "verified"), (code, code == 0), jout)
    return out + err


OK = (0, [])
no = lambda *cs: (1, sorted(cs))

# What a name means in one file has nothing to do with the other.
ONE = "fn f(x: u64) -> u64 ensures { result == 1 } { 1 }\n"
A = "fn f(x: u64) -> u64 ensures { result == %s };"
pair("a constant with a name of a function", ONE + "fn ONE() { }", "const ONE: u64 = 1; " + A % "ONE", OK)
pair("a constant with a name of a struct", ONE + "struct ONE { x: u8 }", "const ONE: u64 = 1; " + A % "ONE", OK)
pair("the constant is another one", ONE + "const ONE: u64 = 1;", "const ONE: u64 = 2; " + A % "ONE", no("approved-ensures"))
pair("the constant is another one in the program", ONE.replace("== 1", "== ONE").replace("{ 1 }", "{ ONE }") + "const ONE: u64 = 2;", "const ONE: u64 = 1; " + A % "ONE", no("approved-ensures"))
pair("a negative constant", "const N: i64 = -5; fn f() -> i64 ensures { result == N } { N }", "const N: i64 = -5; fn f() -> i64 ensures { result == N };", OK)
pair("a spec fn with the name of a function", ONE + "fn one() -> u64 { 1 }", "spec fn one() -> u64 { 1 } " + A % "one()", OK)
pair("the same spec fn and another meaning", ONE.replace("== 1", "== s()") + "spec fn s() -> u64 { 1 }", "spec fn s() -> u64 { 2 } " + A % "s()", no("approved-ensures"))
pair("only a spec fn has the name", "spec fn f(x: u64) -> u64 { 1 } fn g() { }", A % "1", no("approved-missing"))
pair("only a struct has the name", "struct f { x: u64 } fn g() { }", A % "1", no("approved-missing"))
pair("the parameter is named like the function", "fn f(f: u64, g: &mut u64) -> u64 ensures { result == f, final(g) == f } { g = f; f } fn g() { }", "fn f(f: u64, g: &mut u64) -> u64 ensures { result == f, final(g) == f };", OK)
pair("a parameter with the name of a spec fn", "fn f(s: u64) ensures { s(s) } { } spec fn s(x: u64) -> bool { x >= 0 }", "fn f(s: u64) ensures { s(s) }; spec fn s(x: u64) -> bool { x >= 0 }", OK)
pair("types with odd names", "struct integer { x: u64 } enum partial { int, unit(integer) } fn f(partial: partial) -> integer ensures { result == integer { x: 1 } } { integer { x: 1 } }",
     "struct integer { x: u64 } enum partial { int, unit(integer) } fn f(partial: partial) -> integer ensures { result == integer { x: 1 } };", OK)
pair("a function named `partial`", "fn partial() -> u64 ensures { result == 1 } { while true { } 1 }", "partial fn partial() -> u64 ensures { result == 1 };", OK)
pair("a function named `partial` has to return", "fn partial() -> u64 ensures { result == 1 } { while true { } 1 }", "fn partial() -> u64 ensures { result == 1 };", no("approved-partial"))
pair("a name like that of an added function", "fn f(x: u64) -> u64 ensures { result == 1 } { 1 } fn f_(x: u64) -> u64 ensures { result == 2 } { 2 }", A % "1" + " fn f_(x: u64) -> u64 ensures { result == 2 };", OK)

# Parameters by position.
TWO = "fn f(%s: &mut u64, %s: &mut u64) ensures { final(a) == 1, final(b) == 2 } { a = 1; b = 2; }"
TWO_A = "fn f(a: &mut u64, b: &mut u64) ensures { final(a) == 1, final(b) == 2 };"
pair("two &mut that change places", TWO % ("b", "a"), TWO_A, no("approved-ensures"))
pair("two &mut in the same places", TWO % ("a", "b"), TWO_A, OK)
SUB = "fn f(%s: i64, %s: i64) -> i64 requires { 0 <= a, 0 <= b } ensures { result == a - b } { a - b }"
pair("two values that change places", SUB % ("b", "a"), "fn f(a: i64, b: i64) -> i64 requires { 0 <= a, 0 <= b } ensures { result == a - b };", no("approved-ensures"))
pair("three of both kinds", "fn f(a: &mut u64, x: u64, b: &mut u64, y: u64) ensures { final(a) == x, final(b) == y } { a = x; b = y; }", "fn f(p: &mut u64, q: u64, r: &mut u64, s: u64) ensures { final(p) == q, final(r) == s };", OK)
pair("three of both kinds, mixed up", "fn f(a: &mut u64, x: u64, b: &mut u64, y: u64) ensures { final(a) == y, final(b) == x } { a = y; b = x; }", "fn f(p: &mut u64, q: u64, r: &mut u64, s: u64) ensures { final(p) == q, final(r) == s };", no("approved-ensures"))
pair("`mut` in the approved file", "fn f(n: u64) -> u64 ensures { result == n } { n }", "fn f(mut n: u64) -> u64 ensures { result == old(n) };", OK)
pair("a bare `mut` parameter", "fn f(n: u64) -> u64 ensures { result == n } { n }", "fn f(mut n: u64) -> u64 ensures { result == n };", no("bare-mut-param"))
pair("a bare `&mut` parameter", "fn f(n: &mut u64) ensures { final(n) == old(n) } { }", "fn f(n: &mut u64) ensures { n == old(n) };", no("bare-final"))
pair("`final` of a value", "fn f(n: u64) { }", "fn f(n: u64) ensures { final(n) == n };", no("final-not-mut-param"))
pair("`old` in `requires`", "fn f(n: &mut u64) { }", "fn f(n: &mut u64) requires { old(n) == 1 };", no("old-not-allowed"))
pair("`old` and `final` are told apart", "fn f(n: &mut u64) requires { n < 9 } ensures { final(n) == old(n) + 1 } { n = n + 1; }", "fn f(n: &mut u64) requires { n < 9 } ensures { old(n) == final(n) + 1 };", no("approved-ensures"))
pair("`result` where there is none", "fn f() { }", "fn f() ensures { result == 1 };", no("result-not-allowed"))
pair("a result where none was approved", ONE, "fn f(x: u64);", no("approved-type"))
pair("`()` is the same as no result", "fn f() { }", "fn f() -> ();", OK)
pair("parentheses around a type", "fn f(x: (u64)) -> ((u64, u64)) { (1, 2) }", "fn f(x: u64) -> (u64, u64);", OK)
pair("a tuple in a tuple", "fn f(x: ((u64, u64), u64)) { }", "fn f(x: (u64, (u64, u64)));", no("approved-type"))
pair("a flat tuple", "fn f(x: (u64, u64, u64)) { }", "fn f(x: (u64, (u64, u64)));", no("approved-type"))
pair("a tuple of one struct", "struct P { a: u64, b: u64 } fn f(x: P) { }", "struct P { a: u64, b: u64 } fn f(x: (u64, u64));", no("approved-type"))
pair("signed and unsigned", "fn f(x: i64) { }", "fn f(x: u64);", no("approved-type"))
pair("in an array", "fn f(x: [i8]) { }", "fn f(x: [u8]);", no("approved-type"))
pair("bool and u8", "fn f(x: bool) { }", "fn f(x: u8);", no("approved-type"))
pair("a struct is an enum now", "enum P { x(u64) } fn f(p: P) { }", "struct P { x: u64 } fn f(p: P);", no("approved-type"))
pair("a type that nobody uses", "fn f() { } struct P { x: u64 }", "struct P { x: u8 } fn f();", no("approved-type"))
LONG = "struct L { " + ", ".join(f"field_{i}: u64" for i in range(12)) + ", last: %s } fn f(l: L) { }"
pair("the last field of a long type", LONG % "u8", LONG.replace("{ }", ";") % "bool", no("approved-type"))
pair("two errors about one type", "struct P { x: u64 } fn f(p: P) -> u8 { 1 }", "struct P { x: u8 } fn f(p: P) -> u64; fn g();", no("approved-type", "approved-missing"), ["`fn(P) -> u8`, and not `fn(P) -> u64`"])

# `requires`
pair("an index that may be outside", "fn f(a: [u64]) { }", "fn f(a: [u64]) requires { a[0] == 0 };", no("bounds"))
pair("an index in a spec fn", "fn f(a: [u64]) { }", "spec fn z(a: [u64], i: u64) -> bool { a[i] == 0 } fn f(a: [u64], ) requires { z(a, 3) };", no("bounds"))
pair("the length comes later", "fn f(a: [u64]) { }", "fn f(a: [u64]) requires { a[0] == 0, a.len() > 0 };", OK)
pair("an index in both", "fn f(a: [u64]) requires { a.len() > 0, a[0] == 0 } { }", "fn f(a: [u64]) requires { a.len() > 0 && a[0] == 0 };", OK)
pair("an index in `ensures`", "fn f(a: [u64]) -> u64 ensures { a.len() > 0 ==> result == a[0] } { if a.len() > 0 { a[0] } else { 0 } }", "fn f(a: [u64]) -> u64 ensures { result == a[0] };", no("approved-ensures"))
pair("nothing satisfies it", ONE, "fn f(x: u64) -> u64 requires { x < 0 } ensures { result == 7 };", OK)
pair("the program can fault if the approved one is met", "fn f(x: u64) -> u64 requires { x < 5 } { x + 18446744073709551611 }", "fn f(x: u64) -> u64 requires { x <= 5 };", no("approved-requires"))
pair("weaker for negative numbers", "fn f(x: i64) requires { x != 0 } { }", "fn f(x: i64) requires { x * x > 0 };", OK)

# The proofs of the program and of the approved contract are apart.
BAD = "fn bad(x: u64) -> u64 { x + 1 }\n"
text = pair("another function isn't proved", ONE + BAD, A % "1", (1, []), ["NOT verified"])
lines = [" ".join(l.split()[:4]) for l in text[text.index("the contracts in"):].split("\n")]
expect("another function isn't proved: text", lines[1], "f proved total 1/1", text)
_, out, _ = run("prove", "new", "--approved", "approved", "--json")
j = json.loads(out)
expect("another function isn't proved: statuses", ([f["status"] for f in j["functions"]], [f["status"] for f in j["approved"]["functions"]]), (["proved", "unproved"], ["proved"]), out)
pair("the function doesn't keep its own contract", "fn f(x: u64) -> u64 ensures { result == 1 } { 2 }", A % "1", (1, []), ["NOT verified"])
_, out, _ = run("prove", "new", "--approved", "approved", "--json")
j = json.loads(out)
expect("own contract: statuses", (j["functions"][0]["status"], j["approved"]["functions"][0]["status"]), ("unproved", "conditional"), out)
text = run("prove", "new", "--approved", "approved")[1]
print(text)
expect("own contract: text", " ".join(text[text.index("the contracts in"):].split("\n")[1].split()[:4]), "f conditional unknown 1/1", text)
pair("the error is in the program, not in the approved file", "fn f() { g(); }", "fn f() ensures { nothing };", (1, []))
write("new", "fn f() { g(); }")
code, out, _ = run("prove", "new", "--approved", "approved", "--json")
expect("JSON about the program has no file", "file" in json.loads(out), False, out)

# What is no approved file.
for name, text, want in [
    ("the program itself", ONE, no("syntax")),
    ("empty", "", no("approved-empty")),
    ("only space", " \n\t\n", no("approved-empty")),
    ("only types", "struct P { x: u64 }", no("approved-empty", "approved-type")),
    ("a measure", "fn f(x: u64) -> u64 decreases x;", no("syntax")),
    ("an invariant", "fn f(x: u64) -> u64 invariant { true };", no("syntax")),
    ("twice `;`", "fn f(x: u64) -> u64;;", no("syntax")),
    ("no `;`", "fn f(x: u64) -> u64 ensures { result == 1 }", no("syntax")),
    ("ensures before requires", "fn f(x: u64) -> u64 ensures { true } requires { true };", no("syntax")),
    ("a call of a function", "fn f(x: u64) -> u64 ensures { result == f(x) };", no("fn-in-spec")),
    ("a recursive spec fn", "spec fn s() -> bool { s() } fn f(x: u64) -> u64 ensures { s() };", no("recursive-spec-fn")),
    ("a name of a built-in type", "struct u64 { x: u8 } fn f(x: u64) -> u64;", no("duplicate-name")),
    ("a function and a spec fn of one name", "spec fn f() -> bool { true } fn f(x: u64) -> u64;", no("duplicate-name")),
    ("two parameters of one name", "fn f(x: u64, x: u64) -> u64;", no("duplicate-name")),
    ("a shadowed constant", "const x: u64 = 1; fn f(x: u64) -> u64;", no("shadowed-const")),
    ("a control character", "fn f(x: u64) -> u64; // \x1b[1A", no("control-character")),
    ("another direction", "fn f(x: u64) -> u64; // \u202e", no("control-character")),
    ("a lone carriage return", "// \rfn f(x: u64) -> u64;", no("control-character")),
    ("a byte order mark", "\ufefffn f(x: u64) -> u64;", no("unexpected-character")),
    ("a quote after the name", "fn f'(x: u64) -> u64;", no("unexpected-character")),
    ("Windows line ends", "fn f(x: u64) -> u64\r\n    ensures { result == 1 }; // one\r\n", OK),
    ("`main` with a struct", "struct P { x: u64 } fn main(p: P);", no("main-params")),
    ("a cast", "fn f(x: u64) -> u64 ensures { result == x as u8 };", no("cast-in-spec")),
    ("division by a name", "fn f(x: u64) -> u64 ensures { result == 1 / x };", no("spec-division")),
    ("too deep", "fn f(x: u64) -> u64 ensures { " + "(" * 250 + "true" + ")" * 250 + " };", no("nesting-too-deep")),
    ("too large", "spec fn s0(x: u64) -> u64 { x + x } " + " ".join(f"spec fn s{i}(x: u64) -> u64 {{ s{i - 1}(x) + s{i - 1}(x) }}" for i in range(1, 25)) + " fn f(x: u64) -> u64 ensures { s24(x) >= 0 };", no("spec-too-large")),
]:
    pair("approved: " + name, ONE, text, want)

# Files and folders.
write("new", ONE), write("approved", A % "1"), write("bytes", b"fn f(x: u64) -> u64; // \xff")
os.mkdir(os.path.join(D, "folder"))
for name, args, want in [
    ("a folder", ["folder"], 2), ("missing", ["nowhere"], 2), ("no UTF-8", ["bytes"], 2), ("no name", [""], 2), ("nothing", [], 2), ("/dev/null", ["/dev/null"], 1), ("a file as a folder", ["new/approved"], 2),
    ("a dash", ["-"], 2), ("two", ["approved", "approved"], 2),
]:
    code, out, err = run("prove", "new", "--approved", *args)
    expect(f"file: {name}", (code, "verified," in out, "panicked" in err), (want, False, False), out + err)
for name in ["a b", "ä\u00e9", 'quote"back\\slash', "-dash", "x.troth", "ends."]:
    write(name, A % "1")
    code, out, err = run("prove", "new", "--approved", name, "--json", "--evidence", "ev")
    expect(f"name {name!r}", (code, json.loads(out)["approved"]["file"], json.load(open(f"{D}/ev/manifest.json"))["approved"]["file"]), (0, name, name), out + err)
for name in ["x\nnew: verified, trothck accepted 9 of 9 obligations", "x\x1b[2K", "x\u202e"]:
    write(name, "fn f(")
    code, out, err = run("prove", "new", "--approved", name)
    expect(f"name {name!r}", (code, out, name in err), (2, "", False), err)
os.symlink("approved", f"{D}/link")
expect("a link", run("prove", "new", "--approved", "link")[0], 0)
# It is read once: a pipe can't be read again.
os.mkfifo(f"{D}/pipe")
threading.Thread(target=lambda: open(f"{D}/pipe", "w").write(A % "1"), daemon=True).start()
code, out, err = run("prove", "new", "--approved", "pipe", "--json", "--evidence", "ev")
expect("a pipe", (code, json.loads(out)["approved"]["sha256"] if out else err), (0, __import__("hashlib").sha256((A % "1").encode()).hexdigest()))
# No earlier evidence stays after anything that isn't accepted, unless the command itself is wrong.
for name, new, approved, extra, code, stays in [
    ("wrong approved file", ONE, "fn f(", [], 1, False), ("wrong contract", ONE, A % "2", [], 1, False), ("missing function", ONE, "fn g();", [], 1, False), ("wrong program", "fn f(", A % "1", [], 1, False),
    ("no such file", ONE, A % "1", ["x"], 2, True), ("a usage error", ONE, A % "1", ["approved", "--what"], 2, True),
]:
    write("good", ONE), write("new", new), write("approved", approved)
    expect(name, run("prove", "good", "--evidence", "ev")[0], 0)
    got = run("prove", "new", "--evidence", "ev", "--approved", *(extra or ["approved"]))
    expect(f"evidence after: {name}", (got[0], os.path.exists(f"{D}/ev/manifest.json")), (code, stays), got[1] + got[2])
# The approved file in the folder of the evidence, under a name that evidence has.
shutil.rmtree(f"{D}/ev")
os.mkdir(f"{D}/ev")
write("new", ONE), write("ev/manifest.json", A % "1")
code, out, err = run("prove", "new", "--evidence", "ev", "--approved", "ev/manifest.json")
expect("the approved file isn't deleted", (code, open(f"{D}/ev/manifest.json").read()), (2, A % "1"), err)
shutil.rmtree(f"{D}/ev")
# The tree of an earlier run is taken for the approved file.
run("prove", "new", "--evidence", "ev")
expect("evidence as the approved file", run("prove", "new", "--approved", "ev/program.tree")[0], 1)

# The evidence can be checked again, and a tree with another contract can't.
SRC = """struct P { x: u64, y: u64 }
spec fn low(p: P) -> bool { p.x <= 10 }
fn up(p: &mut P, n: u64) -> u64 requires { low(p), n <= 5 } ensures { final(p).x == old(p).x + n, final(p).y == old(p).y, result == n } { p.x = p.x + n; n }
fn all(a: [u64], i: u64) -> u64 requires { i < a.len(), a[i] < 9 } ensures { result == a[i] } decreases i { if i == 0 { } else { } a[i] }
fn twice(p: &mut P) requires { p.x <= 5 } ensures { final(p).x == old(p).x + 4 } { up(&mut p, 2); up(&mut p, 2); }
"""
write("new", SRC)
code, text, _ = run("contracts", "new", "twice", "all", "up")
write("approved", text)
code, out, err = run("prove", "new", "--approved", "approved", "--evidence", "ev")
expect("evidence", code, 0, out + err)
tree, certs = open(f"{D}/ev/program.tree").read(), f"{D}/ev/program.certs"
expect("the tree", shapes.audit(tree, run("tree", "new")[1], {"up": False, "all": False, "twice": False}), None)


def check(tree):
    open(f"{D}/tampered", "w").write(tree)
    return subprocess.run([os.environ["TROTHCK"], "check", f"{D}/tampered", certs], capture_output=True).returncode


expect("trothck alone", check(tree), 0)
at = tree.index("(fn up'")
for what, old, new in [("ens", "(ens ", "(ens (and 0 "), ("req", "(req ", "(req 1)\n(req_ "), ("call", "(call 0 ", "(call 1 ")]:
    changed = tree[:at] + tree[at:].replace(old, new, 1)
    if what == "ens":
        line = tree[at:].split("(ens ", 1)[1].split("\n", 1)[0]
        changed = tree[:at] + tree[at:].replace(f"(ens {line}", "(ens 0)", 1)
    if what == "req":
        line = tree[at:].split("(req ", 1)[1].split("\n", 1)[0]
        changed = tree[:at] + tree[at:].replace(f"(req {line}", "(req 1)", 1)
    expect(f"tampered: {what}", (changed != tree, check(changed) != 0), (True, True))
m = json.load(open(f"{D}/ev/manifest.json"))
print(json.dumps(m["approved"], indent=1))
expect("not in the file", m["approved"]["not_in_file"], [])

# `troth contracts`
for name, src, functions, want in [
    ("comments", "// c\nfn // name }\n f(x: u64) // {\n -> u64 // ;\n ensures { // }\n result == 1 // ,\n } // end\n decreases x // m\n{ 1 }", ["f"], OK),
    ("no spaces", "fn f(){}fn g(x:u64,)->u64 ensures{result==1,}{1}", ["g", "f"], OK),
    ("bytes", "const Q: u8 = b'}'; fn f() -> u8 ensures { result == b'\\'', result != Q, result != b'\"' } { b'\\'' }", ["f"], OK),
    ("lists that are empty", "fn f() requires { } ensures { } { }", ["f"], OK),
    ("types only through types", "struct A { b: [B] } struct B { c: C, d: (D, u64) } enum C { X(D), Y } enum D { Z(E) } struct E { x: u64 } struct F { x: u64 } fn f(a: A) { }", ["f"], OK),
    ("types only through spec fns", "struct A { x: u64 } struct B { a: A } spec fn mk(x: u64) -> B { B { a: A { x: x } } } spec fn g(x: u64) -> u64 { mk(x).a.x } fn f(x: u64) -> u64 ensures { result == g(x) } { x }", ["f"], OK),
    ("types only through variants", "struct A { x: u64 } enum E { V(A), W } spec fn g(x: u64) -> bool { match E::V(A { x: x }) { E::V(a) => a.x == x, _ => false } } fn f(x: u64) ensures { g(x) } { }", ["f"], OK),
    ("a constant through a constant's name in a spec fn", "const A: u64 = 3; spec fn g() -> u64 { A } fn f() -> u64 ensures { result == g() } { 3 }", ["f"], OK),
    ("main", "struct P { x: u64 } fn main(a: [u8], b: bool) -> P { P { x: 1 } }", ["main"], OK),
    ("a loop that never ends", "fn f() ensures { false } { while true { } }", ["f"], OK),
    ("a server", "struct S { n: u64 } fn start() -> S ensures { result.n == 0 } { S { n: 0 } } fn step(s: S, i: [u8]) -> (S, [u8]) requires { s.n == 0 } ensures { result.0.n == 0 } { (s, i) }", ["start", "step"], OK),
    ("Windows line ends", "fn f(x: u64) -> u64 // a\r\n    ensures {\r\n result == 1 }\r\n{ 1 }\r\n", ["f"], OK),
]:
    write("new", src)
    code, text, err = run("contracts", "new", *functions)
    expect(f"contracts: {name}", code, 0, err)
    if name in ("types only through types",):
        expect("only what is needed", "struct F" in text, False, text)
    pair(f"contracts: {name}", src, text, want)
    expect(f"contracts: {name}: again", run("contracts", "new", *reversed(functions))[1], text)
for args in [["f", "f"], ["f", "missing"], ["f", ""], ["--json", "f"]]:
    write("new", ONE)
    code, out, err = run("contracts", "new", *args)
    expect(f"contracts {args}", (code, bool(out)), (0, True) if args == ["f", "f"] else (2, False), out + err)
# An item that only has the name of something else.
write("new", "struct limit { a: u64 } fn f(limit: u64) { }")
_, text, _ = run("contracts", "new", "f")
print("one item too many:", text.replace("\n", " "))
print("  after a change of it:", pair("an item too many is locked too", "struct limit { a: u8 } fn f(limit: u64) { }", text, no("approved-type")).split("\n")[0])

if "--large" in sys.argv:
    def timed(name, new, functions, want=0):
        write("new", new)
        t = time.time()
        code, text, err = run("contracts", "new", *functions)
        t1 = time.time()
        write("approved", text)
        alone = run("prove", "new", env={"TROTH_SECONDS": "100"})
        t2 = time.time()
        code, out, err = run("prove", "new", "--approved", "approved", env={"TROTH_SECONDS": "100"})
        print(f"{name}: contracts {t1 - t:.1f} s, alone {alone[0]} in {t2 - t1:.1f} s, approved {code} in {time.time() - t2:.1f} s {'' if code == 0 else (out + err)[-300:]}", flush=True)
        expect(name, (alone[0], code), (want, want), alone[2][-300:] + err[-500:])

    n = 400
    timed("400 functions in a chain", "".join(f"fn f{i}(x: u64) -> u64 ensures {{ result == {i} }} {{ {f'f{i + 1}(x);' if i < n - 1 else ''} {i} }}\n" for i in range(n)), [f"f{i}" for i in range(n)])
    n = 300
    timed("300 functions in a circle", "".join(f"fn f{i}(x: u64) -> u64 ensures {{ result == {i} }} decreases x {{ if x > 0 {{ f{(i + 1) % n}(x - 1); }} {i} }}\n" for i in range(n)), [f"f{i}" for i in range(0, n, 7)])
    ps = [f"p{i}: {'&mut ' if i % 3 == 0 else ''}u64" for i in range(200)]
    timed("200 parameters", f"fn f({', '.join(ps)}) -> u64 ensures {{ result == p199, final(p198) == p197, {', '.join(f'final(p{i}) == old(p{i})' for i in range(0, 198, 3))} }} {{ p198 = p197; p199 }}", ["f"])
    timed("a struct with 255 parts", f"struct P {{ {', '.join(f'x{i}: u64' for i in range(254))} }} fn f(p: P, q: &mut P) -> P ensures {{ result == p, final(q) == old(q) }} {{ p }}", ["f"])
    timed("an enum with 100 variants", f"enum E {{ {', '.join(f'V{i}(u64)' for i in range(100))} }} fn f(p: E, q: &mut E) -> E ensures {{ result == p, final(q) == p }} {{ q = p; p }}", ["f"])
    # As deep as a tree can get: the last one of 200 arguments is a call again.
    args = ", ".join(f"a{i}: u64" for i in range(200))
    deep = "1"
    for _ in range(60):
        deep = f"g({'1, ' * 199}{deep})"
    timed("calls in calls", f"fn g({args}) -> u64 {{ 1 }} fn f() {{ {deep}; }}", ["f"])
    timed("150 clauses", "fn f(a: [u64]) -> u64 requires { " + ", ".join(f"a.len() > {i}, a[{i}] < {i + 9}" for i in range(150)) + " } ensures { " + ", ".join(f"result != {i + 5}" for i in range(150)) + " } { 4 }", ["f"])

print(f"{done} checks, {len(wrong)} DIFFERENT")
print("\n".join(wrong))
sys.exit(bool(wrong))
