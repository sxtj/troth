#!/usr/bin/env python3
"""Usage: python3 random_obs.py NEW BASE TROTHCK COUNT SEED STEPS

Random obligations about arrays, positions, equal elements, swaps and `perm`. Two versions of `prove_obs FILE STEPS` look for proofs. Prints what
only one of them proves, and the time of each. `trothck refute` has to accept every certificate of NEW, and also certificates with one word
changed; whatever it accepts has to hold for random small values, by core_eval.py. Exit code 1 if something false is accepted.
"""
import os, random, re, subprocess, sys, tempfile
from collections import Counter
from core_eval import *

new, base, ck, count, seed, steps = sys.argv[1:7]
R = random.Random(int(seed))
V, B0, B1, Z = lambda n: ("var", n), ("bvar", 0), ("bvar", 1), ("lit", 0)
INTS, ARRS, PS = [0, 1, 2], [3, 4, 5, 6], [7, 8]
one = lambda *xs: R.choice(xs)
integer = lambda: one(V(R.choice(INTS)), ("lit", R.randint(0, 2)), ("sub", ("len", V(R.choice(ARRS))), ("lit", 1)))
sel = lambda a, i: ("sel", a, i)


def swap(a, i, j):
    return ("upd", ("upd", a, i, sel(a, j)), j, sel(a, i))


def table(width):
    t = [V(R.choice(ARRS)) for _ in range(width)]
    for _ in range(one(0, 0, 0, 1, 1, 2)):
        i, j = integer(), integer()
        v = [integer() for _ in t]
        t = [swap(a, i, j) for a in t] if R.random() < .6 else [("upd", a, i, one(x, sel(a, i))) for a, x in zip(t, v)]
    return t


def fact(width):
    a, b, p = table(width), table(width), V(R.choice(PS))
    if R.random() < .7:
        a, b = [[V(x) for x in (R.sample(ARRS, 2 * width) if width < 3 else ARRS)][k::2] for k in (0, 1)]
    n, i, k = ("len", a[0]), sel(p, B0), R.randrange(11)
    conj = lambda ps: ps[0] if len(ps) == 1 else ("and", ps[0], conj(ps[1:]))
    limit = R.choice([n, n, n, integer()])
    if k <= 1:
        return [("eq", n, ("len", b[0]))]
    if k == 2:
        same = conj([("eq", sel(x, B0), sel(y, B0)) for x, y in zip(a, b)][:R.randint(1, width)])
        return [("all", one(Z, Z, ("lit", 1)), limit, one(same, same, ("imp", ("not", ("eq", B0, integer())), same)))]
    if k == 3:
        x, y = a[0], b[0]
        w = integer()
        return [("eq", sel(x, w), sel(y, w))]
    if k in (4, 5):
        row = [("le", Z, i), ("lt", i, ("len", b[0]))] + [("eq", sel(x, B0), sel(y, i)) if R.random() < .8 else ("eq", sel(y, i), sel(x, B0)) for x, y in zip(a, b)]
        if R.random() < .3:
            row.pop(R.randrange(len(row)))
        facts = [("eq", n, ("len", b[0]))] * one(0, 1, 1) + [("all", Z, limit, conj(row))]
        if R.random() < .9:
            facts.append(("all", Z, limit, ("all", Z, B0, ("not", ("eq", i, sel(p, B1))))))
        return facts
    if k in (6, 7):
        return [("perm", a, b)]
    if k == 8:
        return [("aeq", a[0], b[0])]
    if k == 9:
        return [("not", ("perm", a, b))]
    c = ("le", integer(), integer())
    return [("imp", c, fact(width)[0])]


def random_value(x):
    if x in INTS:
        return R.randint(-1, 2)
    return [R.randint(0, 1) if x in ARRS else R.randint(-1, 2) for _ in range(R.randint(0, 3))]


def holds(hyps, goal, tries):
    n = 0
    lens = R.randint(0, 3)
    for _ in range(tries):
        env = {x: random_value(x) for x in INTS + ARRS + PS}
        if R.random() < .7:
            m = R.randint(0, 3)
            base_a = [R.randint(0, 1) for _ in range(m)]
            p = R.sample(range(m), m)
            env |= {x: one(base_a, [base_a[i] for i in p], [R.randint(0, 1) for _ in range(m)]) for x in ARRS}
            env |= {x: one(p, p, [R.randint(0, 2) for _ in range(m)]) for x in PS}
        if all(form(h, env) for h in hyps):
            n += 1
            if not form(goal, env):
                return env, n
    return None, n


obs = []
for n in range(int(count)):
    width = one(1, 1, 2)
    hyps = [("hasty",)] * 0
    for _ in range(R.randint(2, 7)):
        hyps += fact(width)
    goal = ("perm", table(width), table(width)) if R.random() < .75 else fact(width)[-1]
    obs.append((hyps, goal))
line = lambda h, g: f"(ob 0 0 test ({' '.join(map(text, h))}) {text(g)} ())"
with tempfile.TemporaryDirectory() as d:
    f, g = os.path.join(d, "o"), os.path.join(d, "c")
    open(f, "w").write("".join(line(*o) + "\n" for o in obs))
    outs = []
    for exe in (new, base):
        r = subprocess.run([exe, f, steps], capture_output=True, text=True)
        outs.append([l.split(" ", 2) for l in r.stdout.splitlines()])
        assert len(outs[-1]) == len(obs), r.stderr[-300:]
    for name, o in zip(("new", "base"), outs):
        ms = sorted(int(x[0]) for x in o)
        print(name, Counter(x[1] for x in o), "total ms", sum(ms), "slowest", ms[-3:])
    lost = [o for o, a, b in zip(obs, *outs) if b[1] == "proved" != a[1]]
    slower = sorted(((int(a[0]) - int(b[0]), n) for n, (a, b) in enumerate(zip(*outs)) if a[1] != "proved"), reverse=True)[:3]
    print("proved only by new:", sum(a[1] == "proved" != b[1] for a, b in zip(*outs)), " LOST:", len(lost))
    for o in sorted(lost, key=lambda o: len(line(*o)))[:3]:
        print("  LOST", line(*o))
    for ms, n in slower:
        print("  slower by", ms, "ms:", outs[0][n][1], outs[1][n][1], line(*obs[n]))
    # The certificates, and changed ones.
    cases = []
    for (h, goal), a in zip(obs, outs[0]):
        if a[1] == "proved":
            cases.append((h, goal, a[2], True))
            words = re.findall(r"[()]|[^\s()]+", a[2])
            at = [n for n, w in enumerate(words) if re.fullmatch(r"-?\d+", w)]
            for _ in range(4):
                w, n = list(words), R.choice(at)
                w[n] = str(max(0, int(w[n]) + R.choice([-1, 1])))
                h2 = list(h)
                if R.random() < .7 and h2:
                    h2[R.randrange(len(h2))] = ("true",)
                cases.append((h2, goal, " ".join(w) if R.random() < .5 else a[2], False))
    open(f, "w").write("".join(line(h, g2) + "\n" for h, g2, _, _ in cases))
    open(g, "w").write("(certs " + "\n".join(c for _, _, c, _ in cases) + ")")
    got = subprocess.run([ck, "refute", f, g], capture_output=True, text=True).stdout.splitlines()
    assert len(got) == len(cases)
    bad = 0
    stats = Counter()
    for (h, goal, c, own), v in zip(cases, got):
        ok = v.endswith(" ok)")
        stats[("own" if own else "changed") + (" accepted" if ok else " refused")] += 1
        stats["with permindex, " + ("accepted" if ok else "refused")] += "permindex" in c
        if own and not ok:
            bad += 1
            print("OWN CERTIFICATE REFUSED", line(h, goal))
        if ok:
            env, n = holds(h, goal, 150)
            stats["values that satisfy the hypotheses"] += n
            if env:
                bad += 1
                print("FALSE AND ACCEPTED", line(h, goal), env)
    print(dict(stats))
sys.exit(bad != 0)
