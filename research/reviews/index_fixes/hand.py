#!/usr/bin/env python3
"""Small programs by hand. Each has a contract that needs an index outside of an array for some arguments (`bad`), or that is
right (`good`). `troth prove` has to refuse the first and accept the second.

    TROTH=target/release/troth python3 tools/limit.py --seconds 100 4 python3 research/reviews/index_fixes/hand.py
"""
import json, os, subprocess, sys, tempfile

HEAD = """struct P { x: u8, y: u8 }
struct Q { p: P, b: bool }
struct H { a: [u8], ps: [P] }
enum E { A(u64), B(u8, u8), C }
enum One { V(u64) }
enum Arr { Some([u8]), None }
spec fn one(x: i64) -> i64 { 1 }
spec fn yes(a: [u8], i: i64) -> bool { true }
spec fn at(a: [u8], i: i64) -> i64 { a[i] }
spec fn fst(a: [u8], b: [u8]) -> [u8] { a }
spec fn safe(a: [u8], i: i64) -> bool { 0 <= i && i < a.len() }
spec fn deep(a: [u8], i: i64) -> i64 { one(at(a, i)) }
spec fn unused(a: [u8], i: i64) -> i64 { if true { 1 } else { at(a, i) } }
spec fn px(p: P) -> i64 { p.x }
spec fn opt(o: Arr, i: i64) -> i64 { match o { Arr::Some(a) => a[i], Arr::None => 0 } }
"""
# With `a: [u8], b: [u8], i: u64, j: u64, c: bool, ps: [P], es: [E], qs: [Q], ts: [(u8, E)], os: [One], h: H, e: E, o: Arr`.
# Each is true if an index outside of its array gives 0.
BAD = """one(a[i]) == 1
yes(a, a[i])
one(a[i]) == 1 && one(a[j]) == 1
deep(a, i) == 1
one(one(a[i])) == 1
at(a, i) >= 0
fst(a, b)[i] >= 0
fst(a, b)[i] >= 0 || i < b.len()
i < b.len() ==> fst(a, b)[i] >= 0
a[i] >= 0
a[i] >= 0 || i < a.len()
i < a.len() || a[i] == 0
i >= a.len() || a[i] > 200 || a[j] >= 0 || true
i >= a.len() || a[i] < 0 || a[j] >= 0
i < a.len() ==> a[i] >= 0 && a[j] >= 0
(i < a.len() ==> a[i] >= 0) && a[i] >= 0
(i < a.len() ==> a[i] >= 0) && (c ==> a[i] >= 0)
(c || a[i] >= 0) && (c ==> true)
(c ==> a[i] >= 0) && (!c ==> true)
if c { a[i] >= 0 } else { true }
if c { true } else { a[i] >= 0 }
if i < a.len() { a[i] >= 0 } else { a[i] == 0 }
if a[i] == 0 { true } else { true }
if i < a.len() { true } else { at(a, i) == 0 }
(if c { a[i] } else { 0 }) >= 0
(if i < a.len() { a[i] } else { a[i] }) >= 0
(i < a.len() && a[i] >= 0) || a[i] == 0
(i < a.len() && a[i] >= 0) || i >= a.len() && a[i] == 0
!(i < a.len() && a[i] < 0) && !(a[i] < 0)
c || (c || a[i] >= 0)
(c || c) || a[i] >= 0
(c && c) && a[i] >= 0 || true
(true || c) && (c || !c && a[i] >= 0)
(c || !c) && (a[i] >= 0 || c)
true && true && true && a[i] >= 0
a[i] >= 0 && true && true && true
true && a[i] >= 0 && true && true
false || true && a[i] >= 0
false || false || a[i] >= 0 || true
(false ==> a[i] >= 0) && (true ==> a[i] >= 0)
c ==> !c || a[i] >= 0
(a[i] > 0 ==> i < a.len()) && true
a[i] > 0 ==> i < a.len()
forall k in 0..a.len(): a[k + 1] >= 0
forall k in 0..a.len() + 1: a[k] >= 0
forall k in 0 - 1..a.len(): a[k] >= 0
forall k in 0..a.len(): a[k] >= 0 && a[i] >= 0
(forall k in 0..a.len(): a[k] >= 0) && a[i] >= 0
(forall k in 0..a.len(): a[k] >= 0) && (forall k in 0..a.len() + 1: a[k] >= 0)
(forall k in 0..a.len(): a[k] >= 0) && (forall k in 0..b.len(): a[k] >= 0)
forall k in 0..a[i]: true
forall k in a[i]..0: true
forall k in 0..at(a, i) * 0: a[k] >= 0
exists k in 0..a[i] + 1: k == 0
exists k in 0..9: k == 0 || a[k] == 0
!(exists k in 0..9: a[k] < 0)
exists k in 0..2: if k == 0 { true } else { a[i] >= 0 }
forall k in 0..a.len(): forall m in 0..k + 2: a[m] >= 0
forall k in 0..a.len(): forall m in 0..k + 1: a[m] >= 0 && a[k + 1 - m] >= 0
forall k in 0..a.len(): exists m in 0..k + 2: a[m] >= 0
forall k in 0..a.len(): one(a[a[k]]) == 1
a[a[i]] >= 0 || i >= a.len()
i < a.len() ==> a[a[i]] >= 0
i < a.len() ==> a[a[i] * 0 + i] >= 0 && b[a[i] * 0 + i] >= 0
a[a.len()] == 0
a[0 - 1] == 0
a.len() == a.len() + a[i] * 0
fst(a, b).len() + one(at(a, i)) > 0
permutation(a, a) && a[i] >= 0
permutation(a, b) ==> b[i] >= 0
permutation(a, b) && i < a.len() ==> a[i] >= 0 && b[j] >= 0
a == b && i < a.len() ==> b[i] >= 0 && b[i + 1] >= 0
ps[i].x >= 0
ps[i] == ps[i]
ps[i].x >= 0 && ps[i].y >= 0
i < ps.len() ==> ps[i].x >= 0 && ps[j].x >= 0
px(ps[i]) >= 0
one(ps[i].x) == 1
one(px(ps[i])) == 1
P { x: ps[i].x, y: 0 }.y == 0
P { x: ps[i].x, y: 0 } != P { x: 0, y: 1 }
(ps[i], 1).1 == 1
(1, a[i]).0 == 1
i < ps.len() || ps[i] == P { x: 0, y: 0 }
qs[i].p.x >= 0
qs[i].b ==> i < qs.len()
!qs[i].b || qs[i].b
h.a[i] >= 0
h.ps[i].x >= 0
i < h.a.len() ==> h.a[i] >= 0 && h.ps[i].x >= 0
i < h.ps.len() ==> h.ps[i].x >= 0 && h.a[i] >= 0
match es[i] { E::A(_) => true, E::B(_, _) => true, E::C => true }
match es[i] { _ => true }
match es[i] { E::A(k) => k == 0 || i < es.len(), _ => i < es.len() }
i < es.len() ==> match es[i] { E::A(k) => a[k] >= 0, _ => true }
match e { E::A(k) => a[k] >= 0, _ => true }
match e { E::A(k) => true, E::B(x, y) => a[x] >= 0, E::C => true }
match e { E::A(k) => k < a.len() ==> a[k] >= 0, E::B(x, y) => y < a.len() ==> a[x] >= 0, E::C => true }
match e { E::C => a[i] >= 0, _ => true }
match e { E::C => true, _ => a[i] >= 0 }
match e { E::A(k) => k >= a.len() || a[k] >= 0, _ => a[i] >= 0 }
match E::A(a[i]) { E::A(_) => true, _ => true }
match E::C { E::A(_) => true, E::B(_, _) => true, E::C => a[i] >= 0 }
match One::V(i) { One::V(k) => a[k] >= 0 }
match os[i] { One::V(k) => true }
match os[i] { One::V(k) => k == 0 || i < os.len() }
(match e { E::A(k) => a[k], _ => 0 }) >= 0
one(match e { E::A(k) => a[k], _ => 0 }) == 1
match ts[i].1 { E::A(k) => true, _ => ts[i].0 >= 0 }
i < ts.len() ==> ts[i].0 >= 0 && ts[i + 1].0 >= 0
opt(o, i) >= 0
one(opt(o, i)) == 1
match o { Arr::Some(x) => x[0] >= 0, Arr::None => true }
match o { Arr::Some(x) => x.len() > 0 ==> x[0] >= 0 && x[1] >= 0, Arr::None => true }
permutation(ps, ps) && ps[i].x >= 0
es == es && (es[i] == es[i])
unused(a, a[i]) == 1
(if a.len() == 0 { a } else { b })[0] >= 0
(if a.len() > 0 { a } else { b })[0] >= 0
(match o { Arr::Some(x) => x, Arr::None => a })[0] >= 0
(match o { Arr::Some(x) => x, Arr::None => a }).len() >= a[i] * 0
forall k in 0..ps.len(): ps[k].x >= 0 && ps[k + 1].x >= 0
forall k in 0..ps.len(): ps[ps[k].x].x >= 0
a[i] / 2 >= 0
a[i] % 2 >= 0
-(a[i]) <= 0
a[i] - a[i] == 0
a[i] == a[i]
(a[i] == a[i]) == (a[i] == a[i])
(i < a.len()) == (i < a.len() && a[i] >= 0) && a[i] >= 0""".split("\n")
GOOD = """i < a.len() ==> a[i] >= 0
i >= a.len() || a[i] >= 0
i >= a.len() || a[i] < 0 || a[i] >= 0
i >= a.len() || j >= a.len() || a[i] + a[j] >= 0
i < a.len() && j < a.len() ==> a[i] + a[j] >= 0
i < a.len() ==> j < a.len() ==> a[i] + a[j] >= 0
!(i < a.len()) || at(a, i) >= 0
!(i < a.len() && a[i] < 0)
if i < a.len() { a[i] >= 0 } else { true }
(if i < a.len() { a[i] } else { 0 }) >= 0
one(if i < a.len() { a[i] } else { 0 }) == 1
unused(a, i) == 1
yes(a, i)
safe(a, i) ==> at(a, i) >= 0
safe(a, i) ==> a[i] >= 0 && a[i] >= 0 && a[i] < 256
fst(a, b).len() > i ==> fst(a, b)[i] >= 0
forall k in 0..a.len(): a[k] >= 0
forall k in 0..a.len(): a[a.len() - 1 - k] >= 0
forall k in 0 - 3..a.len() + 3: safe(a, k) ==> a[k] >= 0
forall k in 0..a.len(): forall m in 0..k + 1: a[m] >= 0
forall k in 1..a.len(): a[k - 1] >= 0
exists k in 0..9: k == 0 || k < a.len() && a[k] == 0
(exists k in 0..a.len(): a[k] == 0) || (forall k in 0..a.len(): a[k] > 0)
permutation(a, b) && i < a.len() ==> b[i] >= 0
a == b && i < a.len() ==> b[i] == a[i]
i < ps.len() ==> ps[i].x >= 0 && ps[i].y >= 0
i < ps.len() ==> ps[i] == ps[i]
i < ps.len() ==> px(ps[i]) >= 0
forall k in 0..ps.len(): ps[k].x >= 0
forall k in 0..qs.len(): qs[k].b || !qs[k].b
forall k in 0..ts.len(): ts[k].0 >= 0
permutation(ps, ps)
i < h.ps.len() ==> h.ps[i].x >= 0
i < es.len() ==> match es[i] { E::A(k) => k >= 0, _ => true }
i < os.len() ==> match os[i] { One::V(k) => k >= 0 }
forall k in 0..es.len(): match es[k] { E::A(m) => m < a.len() ==> a[m] >= 0, _ => true }
match e { E::A(k) => k < a.len() ==> a[k] >= 0, E::B(x, y) => x < a.len() ==> a[x] >= 0, E::C => true }
match One::V(i) { One::V(k) => k < a.len() ==> a[k] >= 0 }
match o { Arr::Some(x) => x.len() > 0 ==> x[0] >= 0, Arr::None => true }
match o { Arr::Some(x) => 0 < x.len(), Arr::None => false } ==> opt(o, 0) >= 0
(if a.len() > 0 { 1 } else { 0 }) == 1 ==> a[0] >= 0
i < a.len() ==> a[if c { i } else { 0 }] >= 0
i < a.len() ==> a[i / 2] >= 0
i < a.len() && a[i] < b.len() ==> b[a[i]] >= 0
a.len() == 0 || a[a.len() - 1] >= 0""".split("\n")
PARAMS = ("a: [u8], b: [u8], i: u64, j: u64, c: bool, ps: [P], es: [E], qs: [Q], ts: [(u8, E)], os: [One], h: H, e: E, o: Arr")
# What needs a function of its own: (name, whether it is right, text). `X` is the name.
WHOLE = [
    ("result", False, "fn X(a: [u8]) -> u64 ensures { a[result] == 0 } { a.len() }"),
    ("result guarded late", False, "fn X(a: [u8]) -> u64 ensures { a[result] == 0 && result < a.len() || a[result] == 0 } { a.len() }"),
    ("result one of two", False, "fn X(a: [u8], c: bool) -> u64 ensures { c ==> a[result] >= 0 } { if c { a.len() } else { 0 } }"),
    ("result right", True, "fn X(a: [u8], c: bool) -> u64 requires { a.len() > 0 } ensures { !c ==> a[result] >= 0 } { if c { a.len() } else { 0 } }"),
    ("result array", False, "fn X(a: [u8]) -> [u8] ensures { result[0] == 0 } { [0; 0] }"),
    ("result rows", False, "fn X() -> [P] ensures { result[2].x == 0 } { [P { x: 0, y: 1 }; 2] }"),
    ("result rows right", True, "fn X() -> [P] ensures { result[1].x == 0 } { [P { x: 0, y: 1 }; 2] }"),
    ("result enum", False, "fn X(a: [u8]) -> E ensures { match result { E::A(k) => a[k] == 0, _ => true } } { E::A(a.len()) }"),
    ("final", False, "fn X(m: &mut [u8]) requires { m.len() > 0 } ensures { final(m)[0] == 0 } { m = [0; 0]; }"),
    ("old with final's length", False, "fn X(m: &mut [u8], i: u64) ensures { i < final(m).len() ==> old(m)[i] >= 0 } { m = [0; 9]; }"),
    ("final with old's length", False, "fn X(m: &mut [u8], i: u64) ensures { i < old(m).len() ==> final(m)[i] == 0 } { m = [0; 0]; }"),
    ("old twice", False, "fn X(m: &mut [u8], i: u64) ensures { i < old(m).len() ==> old(m)[i] >= 0 && final(m)[i] == 0 } { m = [0; 0]; }"),
    ("old right", True, "fn X(m: &mut [u8], i: u64) ensures { i < old(m).len() ==> old(m)[i] >= 0 && final(m).len() == 0 } { m = [0; 0]; }"),
    ("old mut", False, "fn X(mut m: [u8]) ensures { old(m)[0] >= 0 } { m = [0; 9]; }"),
    ("rows final", False, "fn X(m: &mut [P], i: u64) ensures { i < old(m).len() ==> final(m)[i].x == 0 } { m = [P { x: 0, y: 0 }; 0]; }"),
    ("requires", False, "fn X(a: [u8], i: u64) requires { a[i] == 0 } { }"),
    ("requires true for 0", False, "fn X(a: [u8], i: u64) requires { a[i] == 0, i <= a.len() } { }"),
    ("requires disjunction", False, "fn X(a: [u8], i: u64) requires { i < a.len() || a[i] == 0 } { }"),
    ("requires unused", False, "fn X(a: [u8], i: u64) requires { one(a[i]) == 1 } { }"),
    ("requires rows", False, "fn X(ps: [P], i: u64) requires { ps[i].x == 0 } { }"),
    ("requires mut", False, "fn X(m: &mut [u8]) requires { m[0] == 0 } { m = [0; 3]; }"),
    ("requires before a loop", False, "fn X(a: [u8]) requires { a[0] == 0 } { while true { } }"),
    ("requires later guard", True, "fn X(a: [u8], i: u64) requires { a[i] == 0, i < a.len() } { }"),
    ("requires false for 0", True, "fn X(a: [u8], i: u64) requires { a[i] == 1 } { }"),
    ("invariant", False, "fn X(a: [u8]) { let mut i: u64 = 0; while i < a.len() invariant { a[i] >= 0 } { i = i + 1; } }"),
    ("invariant at the end", False, "fn X(a: [u8]) requires { a.len() > 0 } { let mut i: u64 = 0; while i < a.len() invariant { i <= a.len(), a[i] >= 0 } { i = i + 1; } }"),
    ("invariant right", True, "fn X(a: [u8]) requires { a.len() > 0 } { let mut i: u64 = 0; while i < a.len() invariant { i <= a.len(), i < a.len() ==> a[i] >= 0, a[0] >= 0 } { i = i + 1; } }"),
    ("invariant unused", False, "fn X(a: [u8]) requires { a.len() > 0 } { let mut i: u64 = 0; while i < a.len() invariant { i <= a.len(), one(at(a, i)) == 1 } { i = i + 1; } }"),
    ("invariant shrinks", False, "fn X(m: &mut [u8]) requires { m.len() == 5 } { let mut i: u64 = 0; while i < 5 invariant { i <= 5, m[0] >= 0 } { m = [0; 0]; i = i + 1; } }"),
    ("invariant rows", False, "fn X(ps: [P]) requires { ps.len() > 0 } { let mut i: u64 = 0; while i < ps.len() invariant { i <= ps.len(), ps[i].x >= 0 } { i = i + 1; } }"),
    ("invariant old", False, "fn X(m: &mut [u8]) { let mut i: u64 = 0; while i < 5 invariant { i <= 5, old(m)[i] >= 0 } { m = [0; 9]; i = i + 1; } }"),
    ("prove twice", False, "fn X(a: [u8], i: u64) { if i < a.len() { prove a[i] >= 0; } prove a[i] >= 0; }"),
    ("prove after a store", False, "fn X(m: &mut [u8]) { m = [1; 3]; prove m[2] == 1; m = [1; 2]; prove m[2] == 0; }"),
    ("prove in a branch", False, "fn X(a: [u8], c: bool) { if c { prove a[0] >= 0; } }"),
    ("callee's requires", False, "fn X_g(a: [u8], i: u64) requires { a[i] == 0 } { }\nfn X(a: [u8]) { }"),
    ("callee's ensures", False, "fn X_g(a: [u8]) -> u64 ensures { a[result] >= 0 } { 0 }\nfn X(a: [u8]) { let i = X_g(a); prove i == 0 || true; }"),
    ("recursion", False, "fn X(a: [u8], n: u64) -> u64 ensures { a[result] >= 0 } { X(a, n) }\nfn X_h(a: [u8]) -> u64 ensures { a[result] >= 0 } { 0 }"),
]


def program():
    out, want = HEAD, {}
    for good, clauses in ((False, BAD), (True, GOOD)):
        for k, clause in enumerate(clauses):
            name = f"{'good' if good else 'bad'}{k}"
            out += f"fn {name}({PARAMS}) ensures {{ {clause} }} {{ }}\n"
            out += f"fn {name}p({PARAMS}) {{ prove {clause}; }}\n"
            # `requires` may be false for an index outside, so it says that the clause is true.
            out += f"fn {name}r({PARAMS}) requires {{ {clause} }} {{ }}\n"
            want |= {name: (good, clause), name + "p": (good, "prove " + clause), name + "r": (good, "requires " + clause)}
    for k, (title, good, text) in enumerate(WHOLE):
        out += text.replace("X", f"whole{k}") + "\n"
        want[f"whole{k}"] = (good, title)
        if "X_" in text:
            # Here the function next to it has the bad contract.
            helper = f"whole{k}_" + text.split("X_")[1].split("(")[0]
            want[helper], _ = (good, title), want.pop(f"whole{k}")
    return out, want


def main():
    src, want = program()
    with tempfile.TemporaryDirectory() as d:
        path = f"{d}/a.troth"
        open(path, "w").write(src)
        ran = subprocess.run([os.environ["TROTH"], "prove", path, "--json"], capture_output=True, text=True)
    if ran.returncode not in (0, 1) or not ran.stdout:
        sys.exit(ran.stderr[:3000])
    wrong = 0
    status = {f["name"]: f["status"] for f in json.loads(ran.stdout)["functions"]}
    for name, (good, text) in want.items():
        if (status[name] == "proved") != good:
            wrong += 1
            print("REFUSED" if good else "ACCEPTED", name, text)
    print(f"{len(want)} functions, {sum(not g for g, _ in want.values())} with an index outside, {wrong} wrong")
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main()
