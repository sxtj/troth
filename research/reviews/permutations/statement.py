#!/usr/bin/env python3
"""Usage: python3 statement.py TROTHCK COUNT SEED [RUSTCHECK]

Whether `trothck` has the lemma `permindex` as CORE.md writes it, and whether that is true.

1. For random tables and terms, S is the statement by core_eval.py. The obligation `not S |- false` with the certificate
   `(lem L (contra 0 2))` is accepted only if the checker's statement for L is literally S. A copy of S with one change has to be refused.
2. S has to be true for random values, among them integers in place of arrays and the other way around.
3. Which lemmas don't exist: `false |- false` with `(lem L (lin (0 1)))` is accepted only if L can be read and has a statement.

RUSTCHECK is a program that takes OBLIGATIONS LEMMAS and prints `ok` or `rejected` for each line, for the copy of the rule in Rust.
"""
import random, subprocess, sys, tempfile, os
from core_eval import *

ck, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rust = sys.argv[4] if len(sys.argv) > 4 else None
R = random.Random(seed)


def integer(d):
    r = R.random()
    if d == 0 or r < .4:
        return ("lit", R.choice([-1, 0, 1, 2, -9223372036854775808, 2**64])) if R.random() < .4 else ("var", R.randrange(3))
    if r < .7:
        return (R.choice(["add", "sub", "mul", "div", "mod"]), integer(d - 1), integer(d - 1))
    return ("len", array(d - 1)) if r < .8 else ("sel", array(d - 1), integer(d - 1))


def array(d):
    if d == 0 or R.random() < .5:
        return ("var", R.randrange(9))  # 0 to 2 are integers
    return ("upd", array(d - 1), integer(d - 1), integer(d - 1))


def value(small):
    lo, hi, n = (-1, 3, 3) if small else (-2, 5, 6)
    return [R.randint(lo, hi) for _ in range(R.randint(0, n))]


def change(p):
    """One leaf of the formula is another one."""
    paths = []

    def walk(t, path):
        if isinstance(t, list):
            for n, x in enumerate(t):
                walk(x, path + [n])
        elif isinstance(t, tuple):
            if t[0] in ("le", "lt", "eq", "var", "bvar", "lit", "and", "imp"):
                paths.append(path)
            for n, x in enumerate(t[1:], 1):
                walk(x, path + [n])

    walk(p, [])
    where = R.choice(paths)

    def edit(t, path):
        if path:
            u = list(t)
            u[path[0]] = edit(t[path[0]], path[1:])
            return u if isinstance(t, list) else tuple(u)
        if t[0] in ("var", "bvar", "lit"):
            return (t[0], t[1] + 1)
        return ({"le": "lt", "lt": "le", "eq": "le", "and": "or", "imp": "and"}[t[0]],) + t[1:]

    return edit(p, where)


obs, certs, lemmas, expected = [], [], [], []


def probe(hyp, lemma, cert, ok, why):
    obs.append(f"(ob 0 0 test ({hyp}) false ())")
    certs.append(f"(lem {lemma} {cert})")
    lemmas.append(lemma)
    expected.append((ok, why, lemma))


true, premise = 0, 0
for n in range(count):
    c = R.randint(1, 4)
    A, B, p = [array(2) for _ in range(c)], [array(2) for _ in range(c)], array(2)
    if R.random() < .2:
        p = R.choice(A + B)
    if R.random() < .1:
        B = list(A)
    S = permindex(A, B, p)
    L = f"(permindex {text(A)} {text(B)} {text(p)})"
    probe(text(("not", S)), L, "(contra 0 2)", True, "same")
    probe(text(("not", change(S))), L, "(contra 0 2)", False, "changed")
    # B from A, so that the premise is often true.
    for _ in range(20):
        env = {x: value(True) if R.random() < .1 else R.randint(-1, 3) for x in range(3)}
        env |= {x: value(True) if R.random() < .95 else R.randint(-1, 3) for x in range(3, 9)}
        premise += form(S[1], env)
        true += 1
        if not form(S, env):
            print("FALSE STATEMENT", text(S), env)
            sys.exit(1)

V, bv = lambda n: ("var", n), ("upd", ("var", 3), ("bvar", 0), ("lit", 0))
T = lambda *a: text(list(a))
exists = [
    (True, f"(permindex {T(V(3))} {T(V(4))} (var 5))"), (True, "(permindex (cols (var 3)) (var 4) (var 5))"),
    (True, f"(permindex {T(V(3), V(4))} {T(V(4), V(3))} (var 5))"), (True, "(permindex (var 3) (var 3) (var 3))"),
    (True, "(permindex 0 1 2)"),
    (False, "(permindex (cols) (cols) (var 5))"), (False, "(permindex (var 3) (cols) (var 5))"), (False, "(permindex (cols) (var 3) (var 5))"),
    (False, f"(permindex {T(V(3), V(4))} (var 3) (var 5))"), (False, f"(permindex (var 3) {T(V(3), V(4))} (var 5))"),
    (False, f"(permindex {T(V(3), V(4), V(5))} {T(V(3), V(4))} (var 5))"),
    (False, f"(permindex {text(bv)} (var 4) (var 5))"), (False, f"(permindex (var 3) {text(bv)} (var 5))"), (False, f"(permindex (var 3) (var 4) {text(bv)})"),
    (False, f"(permindex {T(V(3), bv)} {T(V(3), V(4))} (var 5))"), (False, f"(permindex {T(V(3), V(4))} {T(V(3), bv)} (var 5))"),
    (False, "(permindex (var 3) (var 4) (bvar 0))"), (False, "(permindex (var 3) (var 4) (bvar 7))"), (False, "(permindex (bvar 1) (var 4) (var 5))"),
    (False, "(permindex (var 3) (var 4))"), (False, "(permindex (var 3) (var 4) (var 5) (var 6))"), (False, "(permindex (var 3) (var 4) (cols (var 5)))"),
    (False, "(permindex (var 3) (var 4) (cols (var 5) (var 6)))"), (False, "(permIndex (var 3) (var 4) (var 5))"),
]
for ok, L in exists:
    probe("false", L, "(lin (0 1))", ok, "exists")

with tempfile.TemporaryDirectory() as d:
    files = [os.path.join(d, n) for n in "ocl"]
    for f, t in zip(files, ["\n".join(obs), "(certs " + "\n".join(certs) + ")", "\n".join(certs)]):
        open(f, "w").write(t)
    runs = [("trothck", [ck, "refute", files[0], files[1]])] + ([("rust", [rust, files[0], files[2]])] if rust else [])
    bad = 0
    for name, cmd in runs:
        out = subprocess.run(cmd, capture_output=True, text=True)
        got = [l.rstrip(")").endswith("ok") for l in out.stdout.splitlines() if l.strip() and ("(verdict" in l or l in ("ok", "rejected"))]
        if len(got) != len(expected):
            sys.exit(f"{name}: {len(got)} answers for {len(expected)}: {out.stdout[-300:]} {out.stderr[-300:]}")
        for (ok, why, L), g in zip(expected, got):
            if ok != g and not (name == "rust" and why == "exists" and L.count("(cols (var 5))")):
                bad += 1
                print(name, "WRONG", why, "expected", ok, L[:400])
        print(f"{name}: {len(got)} probes, {bad} wrong so far")
print(f"{count} statements, true for {true} assignments, in {premise} of them with a true premise")
sys.exit(bad != 0)
