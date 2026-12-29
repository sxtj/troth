#!/usr/bin/env python3
"""Random ifs before `*`, `/` and `%`, with claims fitted to 300 runs of a small evaluator, so that most are true.

    arith.py DIR SEED FILES NAME=TROTH:TROTHCK..      reports claims that not all of the versions prove, and the slowest files
"""
import json, os, random, subprocess, sys, time

out, seed, files = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
versions = {n: v.split(":") for n, v in (a.split("=") for a in sys.argv[4:])}
V = ["a", "b", "x", "y"]
quot = lambda a, b: abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
OPS = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b, "/": quot, "%": lambda a, b: a - b * quot(a, b)}


def function(R, i):
    code, run = [], []
    def assign(ind):
        v, w = R.choice("xy"), R.choice(V)
        op, k = R.choice(["+", "+", "-", "*"]), R.randint(1, 4)
        u = R.choice(V) if op in "+-" and R.random() < 0.3 else k
        code.append(f"{'    ' * ind}{v} = {w} {op} {u};")
        return lambda m: m.__setitem__(v, OPS[op](m[w], m[u] if u in m else u))
    for _ in range(R.randint(1, 5)):
        if R.random() < 0.75:
            c = R.choice([("c", lambda m: m["c"]), ("d", lambda m: m["d"]), ("a < b", lambda m: m["a"] < m["b"]), ("x < 9", lambda m: m["x"] < 9)])
            code.append(f"    if {c[0]} {{"); s = assign(2); t = None
            if R.random() < 0.4: code.append("    } else {"); t = assign(2)
            code.append("    }")
            run.append(lambda m, c=c, s=s, t=t: s(m) if c[1](m) else t and t(m))
        else: run.append(assign(1))
    op = R.choice("**/%%")
    l, r = R.choice("xy"), R.choice([*V, *V, 2, 3, 6])
    if op in "/%" and isinstance(r, str): code.append(f"    if {r} < 1 {{ return 0; }}")
    code.append(f"    {l} {op} {r}")
    seen = []
    for _ in range(300):
        big = R.choice([2, 9, 100])
        m = {"a": R.randint(0, big), "b": R.randint(0, big), "c": R.random() < .5, "d": R.random() < .5}
        m |= {"x": m["a"], "y": m["b"]}; start = dict(m)
        for s in run: s(m)
        if op in "/%" and isinstance(r, str) and m[r] < 1: res = 0
        else: res = OPS[op](m[l], m[r] if isinstance(r, str) else r)
        seen.append((start, res))
    claims = []
    for g, ok in [("", lambda m: True), ("c ==> ", lambda m: m["c"]), ("!d ==> ", lambda m: not m["d"])]:
        s = [(m, r) for m, r in seen if ok(m)]
        for q in (2, 3, 4):
            if len({r % q for _, r in s}) == 1: claims.append(f"{g}result % {q} == {s[0][1] % q}" if s[0][1] % q == 0 else "true")
        for t, f in [("0", lambda m: 0), ("a", lambda m: m["a"]), ("a * b", lambda m: m["a"] * m["b"]), ("a * a", lambda m: m["a"] ** 2), ("a + b", lambda m: m["a"] + m["b"])]:
            d = [r - f(m) for m, r in s]
            if max(d) <= 20: claims.append(f"{g}result <= {t} + {max(d)}")
            if min(d) >= -20: claims.append(f"{g}result >= {t} - {-min(d)}" if min(d) < 0 else f"{g}result >= {t} + {min(d)}")
    R.shuffle(claims)
    ens = "".join(f"    {c},\n" for c in claims[:6])
    return f"fn f{i}(a: i64, b: i64, c: bool, d: bool) -> i64\nrequires {{ 0 <= a, a <= 100, 0 <= b, b <= 100 }}\nensures {{\n{ens}}}\n{{\n    let mut x = a; let mut y = b;\n" + "\n".join(code) + "\n}\n"


times, proved, count = {n: [] for n in versions}, {n: 0 for n in versions}, 0
for n in range(seed, seed + files):
    R = random.Random(n)
    path = f"{out}/{n}.troth"
    open(path, "w").write("".join(function(R, i) for i in range(4)))
    res = {}
    for name, (troth, trothck) in versions.items():
        t = time.time()
        p = subprocess.run([troth, "prove", path, "--json"], capture_output=True, text=True, env=os.environ | {"TROTHCK": trothck})
        times[name].append((round(time.time() - t, 1), n))
        if p.returncode == 2 or "functions" not in p.stdout: print(n, name, p.stderr[-300:], p.stdout[:300]); break
        res[name] = [(f["name"], o["kind"], o["line"], o["proved"], o.get("goal", "")) for f in json.loads(p.stdout)["functions"] for o in f["obligations"]]
        proved[name] += sum(o[3] for o in res[name])
    if len(res) < len(versions): continue
    rows = list(zip(*res.values())); count += len(rows)
    for row in rows:
        if len({o[3] for o in row}) > 1:
            print(f"{n} {row[0][:3]} proved by {[v for v, o in zip(res, row) if o[3]]}: {max(o[4] for o in row)}")
print(f"{count} obligations, proved {proved}")
for n in versions: print(n, "total", round(sum(t for t, _ in times[n]), 1), "slowest", sorted(times[n])[-5:])
