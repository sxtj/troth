#!/usr/bin/env python3
"""Random functions with `&mut` parameters against twins that take the values and return a tuple with the final ones.

    twins.py TROTH DIR SEED FILES      FUNCTIONS=12 for each file, CLAIMS=8 for each function

The code has ifs, loops, early returns, `match`, calls with `&mut` and struct fields. A small evaluator in here runs each function
on 400 inputs, and claims about `old`, `final` and `result` are fitted to what it saw, so most of them are true. Reports every
claim that only one of the two versions proves.
"""
import json, os, random, re, subprocess, sys

troth, out, seed, files = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
FUNCTIONS, CLAIMS = int(os.environ.get("FUNCTIONS", 12)), int(os.environ.get("CLAIMS", 8))
R = None
PLACES = ["x", "y", "s.u", "s.v"]  # what a function can change for its caller
HEAD = """struct S { u: i64, v: i64 }
enum E { A(i64), B, C(i64, bool) }
"""
HELP = {True: """fn bump(k: i64, p: &mut i64) -> i64
    requires { 0 <= k, k <= 9, -9999 <= p, p <= 9999 } ensures { final(p) == old(p) + k, result == old(p) }
{ let r = p; p = p + k; r }
fn floor(p: &mut i64) ensures { final(p) >= 0, old(p) >= 0 ==> final(p) == old(p), old(p) < 0 ==> final(p) == 0 }
{ if p < 0 { p = 0; } }
fn swap(p: &mut i64, q: &mut i64) ensures { final(p) == old(q), final(q) == old(p) }
{ let t = p; p = q; q = t; }
""", False: """fn bump(k: i64, mut p: i64) -> (i64, i64)
    requires { 0 <= k, k <= 9, -9999 <= p, p <= 9999 } ensures { result.1 == old(p) + k, result.0 == old(p) }
{ let r = p; p = p + k; (r, p) }
fn floor(mut p: i64) -> i64 ensures { result >= 0, old(p) >= 0 ==> result == old(p), old(p) < 0 ==> result == 0 }
{ if p < 0 { p = 0; } p }
fn swap(mut p: i64, mut q: i64) -> (i64, i64) ensures { result.0 == old(q), result.1 == old(p) }
{ let t = p; p = q; q = t; (p, q) }
"""}


class Return(Exception): pass


def expr():
    k = R.randint(-4, 4)
    if R.random() < 0.15: return (None, k)
    return (R.choice(["a", "b", "z", *PLACES]), R.choice([0, 0, k]))


def show(e): return f"({e[1]})" if e[0] is None else e[0] if e[1] == 0 else f"{e[0]} + ({e[1]})"
def value(e, m): return e[1] + (m[e[0]] if e[0] else 0)


def cond():
    return ("c",) if R.random() < 0.3 else (R.choice(["<", "<=", "=="]), expr(), expr())


def show_cond(c): return "c" if c[0] == "c" else f"{show(c[1])} {c[0]} {show(c[2])}"
def holds(c, m):
    if c[0] == "c": return m["c"]
    a, b = value(c[1], m), value(c[2], m)
    return a < b if c[0] == "<" else a <= b if c[0] == "<=" else a == b


def stmts(n, depth, loops=True):
    out = []
    for i in range(n):
        r = R.random()
        if r < 0.32 or depth == 0: out.append(("set", R.choice(["z", *PLACES]), expr()))
        elif r < 0.52: out.append(("if", cond(), stmts(R.randint(1, 2), depth - 1, loops), stmts(R.randint(0, 2), depth - 1, loops)))
        elif r < 0.62: out.append(("ifret", cond(), stmts(R.randint(0, 2), 0), expr()))
        elif r < 0.72: out.append(("match", stmts(1, depth - 1, loops), stmts(1, depth - 1, loops), R.random() < 0.5))
        elif r < 0.80: out.append(("bump", R.choice(["z", *PLACES]), R.randint(0, 9), R.choice(PLACES)))
        elif r < 0.86: out.append(("floor", R.choice(PLACES)))
        elif r < 0.92: out.append(("swap", *R.sample(PLACES, 2)))
        elif loops: out.append(("loop", *R.sample(PLACES, 2), R.randint(1, 4), R.randint(1, 3), cond(), R.random() < 0.5, expr()))
    return out


def run(ss, m):
    for s in ss:
        k = s[0]
        if k == "set": m[s[1]] = value(s[2], m)
        elif k == "if": run(s[2] if holds(s[1], m) else s[3], m)
        elif k == "ifret":
            if holds(s[1], m):
                run(s[2], m); m["result"] = value(s[3], m); raise Return
        elif k == "match":
            if m["e"][0] == "A": m["z"] = m["e"][1]; run(s[1], m)
            elif m["e"][0] == "B" or s[3]: run(s[2], m)
            else: m["z"] = m["e"][1]
        elif k == "bump": old = m[s[3]]; m[s[3]] += s[2]; m[s[1]] = old
        elif k == "floor": m[s[1]] = max(0, m[s[1]])
        elif k == "swap": m[s[1]], m[s[2]] = m[s[2]], m[s[1]]
        elif k == "loop":
            _, p, q, n, d, c, early, e = s
            for _ in range(n):
                m[p] += d
                if holds(c, m): m[q] += 1
                if early and m[p] == m["a"]: m["result"] = value(e, m); raise Return


names = 0
def text(ss, ref, back, ind):
    global names
    t = "    " * ind
    out = ""
    for s in ss:
        k = s[0]; names += 1; n = names
        if k == "set": out += f"{t}{s[1]} = {show(s[2])};\n"
        elif k == "if":
            out += f"{t}if {show_cond(s[1])} {{\n{text(s[2], ref, back, ind + 1)}{t}}}"
            out += f" else {{\n{text(s[3], ref, back, ind + 1)}{t}}}\n" if s[3] else "\n"
        elif k == "ifret": out += f"{t}if {show_cond(s[1])} {{\n{text(s[2], ref, back, ind + 1)}{t}    return {back(show(s[3]))};\n{t}}}\n"
        elif k == "match":
            out += f"{t}match e {{\n{t}    E::A(k{n}) => {{\n{t}    z = k{n};\n{text(s[1], ref, back, ind + 1)}{t}    }}\n"
            if s[3]: out += f"{t}    _ => {{\n{text(s[2], ref, back, ind + 1)}{t}    }}\n{t}}}\n"
            else: out += f"{t}    E::B => {{\n{text(s[2], ref, back, ind + 1)}{t}    }}\n{t}    E::C(k{n}, _) => {{ z = k{n}; }}\n{t}}}\n"
        elif k == "bump": out += f"{t}{s[1]} = bump({s[2]}, &mut {s[3]});\n" if ref and s[1] == "z" else \
            f"{t}let r{n} = bump({s[2]}, &mut {s[3]}); {s[1]} = r{n};\n" if ref else f"{t}let r{n} = bump({s[2]}, {s[3]}); {s[3]} = r{n}.1; {s[1]} = r{n}.0;\n"
        elif k == "floor": out += f"{t}floor(&mut {s[1]});\n" if ref else f"{t}{s[1]} = floor({s[1]});\n"
        elif k == "swap": out += f"{t}swap(&mut {s[1]}, &mut {s[2]});\n" if ref else f"{t}let r{n} = swap({s[1]}, {s[2]}); {s[1]} = r{n}.0; {s[2]} = r{n}.1;\n"
        elif k == "loop":
            _, p, q, m, d, c, early, e = s
            out += f"{t}let mut i{n}: i64 = 0; let p{n} = {p}; let q{n} = {q};\n"
            out += f"{t}while i{n} < {m} invariant {{ 0 <= i{n}, i{n} <= {m}, {p} == p{n} + {d} * i{n}, q{n} <= {q}, {q} <= q{n} + i{n} }} decreases {m} - i{n} {{\n"
            out += f"{t}    {p} = {p} + {d};\n{t}    if {show_cond(c)} {{ {q} = {q} + 1; }}\n"
            if early: out += f"{t}    if {p} == a {{ return {back(show(e))}; }}\n"
            out += f"{t}    i{n} = i{n} + 1;\n{t}}}\n"
    return out


def spec(t, ref):
    """`("final", "s.u")` in one of the two versions."""
    kind, p = t
    if kind == "in": return p
    if kind == "result": return "result" if ref else "result.0"
    base, *field = p.split("."); field = "".join("." + f for f in field)
    if kind == "old": return f"old({base}){field}"
    return f"final({base}){field}" if ref else f"result.{['x', 'y', 's'].index(base) + 1}{field}"


def claims(runs):
    terms = [("in", "a"), ("in", "b"), ("result", "")] + [(k, p) for k in ("old", "final") for p in PLACES]
    get = lambda t, r: r[1]["result"] if t[0] == "result" else r[0][t[1]] if t[0] in ("in", "old") else r[1][t[1]]
    guards = [("", lambda r: True), ("c ==> ", lambda r: r[0]["c"]), ("!c ==> ", lambda r: not r[0]["c"]), ("a < b ==> ", lambda r: r[0]["a"] < r[0]["b"])]
    out, tries = [], 0
    while len(out) < CLAIMS and tries < 200:
        tries += 1
        (g, ok), t, u = R.choice(guards), R.choice(terms[2:3] + terms[7:]), R.choice(terms)
        if R.random() < 0.6 and t[0] == "final": u = ("old", t[1])
        if t == u: continue
        ds = [get(t, r) - get(u, r) for r in runs if ok(r)]
        if len(ds) < 30: continue
        lo, hi = min(ds), max(ds)
        if lo == hi: op, k = "==", lo
        elif hi <= 12: op, k = "<=", hi
        elif lo >= -12: op, k = ">=", lo
        else: continue
        out.append(lambda ref, g=g, t=t, u=u, op=op, k=k: f"{g}{spec(t, ref)} {op} {spec(u, ref)} + ({k})")
    return out


def function(i):
    global names
    body, last = stmts(R.randint(2, 5), 2), expr()
    runs = []
    for _ in range(400):
        big = R.choice([3, 8, 100])
        m = {v: R.randint(-big, big) for v in ["a", "b", *PLACES]}
        m |= {"c": R.random() < 0.5, "e": (R.choice("ABC"), R.randint(-big, big)), "z": 0}
        start = dict(m)
        try: run(body, m); m["result"] = value(last, m)
        except Return: pass
        runs.append((start, m))
    cs, both = claims(runs), []
    for ref in (True, False):
        names = 0
        back = (lambda e: e) if ref else (lambda e: f"({e}, x, y, s)")
        kind = (lambda t: f"&mut {t}") if ref else (lambda t: t)
        mut = "" if ref else "mut "
        bounds = ", ".join(f"-100 <= {v}, {v} <= 100" for v in ["a", "b", *PLACES])
        bounds += ", match e { E::A(k) => -100 <= k && k <= 100, E::B => true, E::C(k, _) => -100 <= k && k <= 100 }"
        both.append(f"fn f{i}(a: i64, b: i64, c: bool, e: E, {mut}x: {kind('i64')}, {mut}y: {kind('i64')}, {mut}s: {kind('S')}) -> {'i64' if ref else '(i64, i64, i64, S)'}\n"
                    f"requires {{ {bounds} }}\nensures {{\n" + "".join(f"    {c(ref)},\n" for c in cs) + "}\n{\n    let mut z: i64 = 0;\n"
                    + text(body, ref, back, 1) + f"    {back(show(last))}\n}}\n")
    return both


def failures(path):
    p = subprocess.run([troth, "prove", path, "--json"], capture_output=True, text=True)
    if p.returncode == 2 or not p.stdout: return None, p.stderr[-500:]
    return p.stdout, p.stderr


total = [0, 0, 0]
for n in range(files):
    R = random.Random(seed + n)
    pair = [function(i) for i in range(FUNCTIONS)]
    got = []
    for j, ref in enumerate((True, False)):
        path = f"{out}/t{seed + n}{'ab'[j]}.troth"
        open(path, "w").write(HEAD + HELP[ref] + "".join(p[j] for p in pair))
        got.append(failures(path))
    if None in (got[0][0], got[1][0]):
        print(f"{seed + n}: no answer: {got[0][1]} {got[1][1]}"); continue
    a, b = (json.loads(g[0]) for g in got)
    if n == 0 and os.environ.get("SHOW"): print(json.dumps(a)[:3000])
    if "functions" not in a or "functions" not in b: print(seed + n, "doesn't compile", got[0][0][:600], got[1][0][:600]); continue
    key = lambda j: [(f["name"], o["kind"], o["proved"]) for f in j["functions"] for o in f["obligations"]]
    a, b = key(a), key(b)
    total[0] += len(a); total[1] += sum(x[2] for x in a); total[2] += sum(x[2] for x in b)
    for f in sorted({x[0] for x in a}):
        for kind in sorted({x[1] for x in a if x[0] == f}):
            x, y = ([q[2] for q in l if q[0] == f and q[1] == kind] for l in (a, b))
            if x != y: print(f"{seed + n} {f} {kind}: by reference {sum(x)} of {len(x)}, by value {sum(y)} of {len(y)}")
print(f"{files} pairs of files, {total[0]} obligations, {total[1]} proved by reference and {total[2]} by value")
