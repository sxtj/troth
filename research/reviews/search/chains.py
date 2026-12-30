#!/usr/bin/env python3
"""Random programs for `research/reviews/arrays/cost.py` with 10 to 30 functions that pass three arrays on, often in circles: more than the 8 rounds of
the printer. chains.py DIR TROTH FIRST COUNT"""
import random, subprocess, sys

def program(seed):
    r = random.Random(seed); n = r.randint(10, 30); kinds = ["", "", "&mut ", "mut "]
    sig = [[r.choice(kinds) for _ in range(3)] for _ in range(n)]
    out = ["fn next(a: [i64]) -> [i64] { let mut b = [1; a.len()]; if a.len() > 0 { b[0] = a[0] / 2; } b }"]
    circle, plain = r.random() < .6, r.random() < .7
    # A column that nobody changes, so that arrays stay borrowed for longer than the printer has rounds.
    if plain:
        for h in sig: h[0] = ""
        for h in sig: h[1] = "&mut "
    for i in range(n):
        body, xs = [], {f"p{j}": sig[i][j] != "" for j in range(3)}
        def call(g, d):
            args, used = [], set()
            for h in sig[g]:
                can = [x for x, m in xs.items() if (m or h != "&mut ") and not (h == "&mut " and x in used)]
                if not can: return None
                x = r.choice(can)
                if plain and not args and r.random() < .95: x = "p0" if r.random() < .8 or len(can) < 4 else can[-1]
                if h == "&mut ": used.add(x)
                args.append(("&mut " if h == "&mut " else "") + x)
            return f"f{g}({', '.join(args)}, i, {d})"
        for _ in range(r.choice([0, 0, 1, 2])):
            a = r.choice(list(xs)); k = r.random()
            if k < .3: body.append(f"if i < {a}.len() {{ s = s + {a}[i] % 7; }}")
            elif k < .5 and xs[a]: body.append(f"if i < {a}.len() {{ {a}[i] = s; }}")
            elif k < .7: v = f"v{len(xs)}"; body.append(f"let mut {v} = {a};"); xs[v] = True
            elif k < .85: v = f"v{len(xs)}"; body.append(f"let mut {v} = next({a});"); xs[v] = True
            elif xs[a]: body.append(f"{a} = {r.choice(list(xs))};")
        g = i + 1 if i + 1 < n else 0
        if g or circle:
            c = call(g, "d - 1") or call(g, "d - 1")
            if c: body.append(f"s = s + {c} % 5;")
        if False:  # two calls take 2^d steps
            c = call(r.randrange(i + 2, n), "d - 1"); body.append(f"s = s + {c} % 5;" if c else "")
        if r.random() < .25: a = r.choice(list(xs)); body.append(f"if i < {a}.len() {{ s = s + {a}[i] % 7; }}")
        ps = ", ".join(f"{'mut ' if h == 'mut ' else ''}p{j}: {'&mut ' if h == '&mut ' else ''}[i64]" for j, h in enumerate(sig[i]))
        out.append(f"fn f{i}({ps}, i: u64, d: u64) -> i64 {{ let mut s: i64 = 0; if d == 0 {{ return 1; }} {' '.join(body)} s }}")
    args = [("&mut " if h == "&mut " else "") + x for h, x in zip(sig[0], ["a", r.choice("ab") if sig[0][1] != "&mut " and sig[0][0] != "&mut " else "b", r.choice(["c", "a"]) if "&mut " not in sig[0] else "c"])]
    out.append(f"fn main(n: u64, d: u64) -> i64 {{ let mut a = [1; n]; let mut b = [2; n]; let mut c = a; let mut i: u64 = 0; let mut s: i64 = 0; while i < n {{ s = s + f0({', '.join(args)}, i, d); i = i + 1; }} s }}")
    return "\n".join(out) + "\n"

folder, troth, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); kept = 0
for seed in range(first, first + count):
    p = f"{folder}/{seed}"; open(p + ".troth", "w").write(program(seed))
    core = subprocess.run([troth, "core", p + ".troth"], capture_output=True, text=True)
    if core.returncode: print(seed, (core.stdout + core.stderr)[:300]); continue
    kept += 1; open(p + ".core", "w").write(core.stdout)
    open(p + ".calls", "w").writelines(f"{core.stdout.count('(fn ') - 1}|{n} {d}|\n" for n, d in ((3, 12), (12, 30), (12, 70)))
print(kept, "of", count, "programs")
