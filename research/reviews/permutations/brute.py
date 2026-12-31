#!/usr/bin/env python3
"""Usage: python3 brute.py RANDOM_COUNT SEED

Whether the statement of `permindex` (core_eval.py, from CORE.md) is true, on every small assignment and on random larger ones that satisfy
most of its premise. Also for each part of the premise whether the statement is false without it, so that each of them is needed.
"""
import itertools, random, sys
from core_eval import *

count, R = int(sys.argv[1]), random.Random(int(sys.argv[2]))
lists = lambda vals, n: [list(x) for k in range(n + 1) for x in itertools.product(vals, repeat=k)]


def variants(S):
    """The statement, and the statement without each leaf of its premise."""
    leaves = []

    def walk(p, path):
        if p[0] in ("and", "all"):
            for n in ([1, 2] if p[0] == "and" else [3]):
                walk(p[n], path + [n])
        else:
            leaves.append(path)

    def drop(p, path):
        if not path:
            return ("true",)
        q = list(p)
        q[path[0]] = drop(p[path[0]], path[1:])
        return tuple(q)

    walk(S[1], [])
    return [("imp", drop(S[1], l), S[2]) for l in leaves]


def run(c, envs, what, show=True):
    A, B, p = [("var", n) for n in range(c)], [("var", n) for n in range(c, 2 * c)], ("var", 2 * c)
    S = permindex(A, B, p)
    without = variants(S)
    n = premise = 0
    needed = [None] * len(without)
    for vals in envs:
        env = dict(enumerate(vals))
        n += 1
        ok = form(S[1], env)
        premise += ok
        if ok and not form(S[2], env):
            sys.exit(f"FALSE: {env}")
        for k, s in enumerate(without):
            if needed[k] is None and not form(s, env):
                needed[k] = vals
    print(f"{what}: {n} assignments, premise true in {premise}, never false")
    for s, e in zip(without, needed) if show else []:
        print("   needed:", e if e else "NO COUNTEREXAMPLE FOUND WITHOUT THIS", "" if e else text(s[1]))


run(1, itertools.product(lists((0, 1, 2), 3), lists((0, 1, 2), 3), lists((-1, 0, 1, 2, 3), 3)), "one column, up to 3 rows")
run(2, itertools.product(*[lists((0, 1), 2)] * 4, lists((-1, 0, 1, 2), 3)), "two columns, up to 2 rows")


def near(c):
    for _ in range(count):
        n = R.randint(0, 6)
        B = [[R.randint(-1, 1) for _ in range(n)] for _ in range(c)]
        p = R.sample(range(n), n)
        # Later columns are often shorter or longer than the first ones.
        B = [b if k == 0 or R.random() < .5 else b[:R.randint(0, n)] + [R.randint(-1, 1)] * R.choice([0, 0, 2]) for k, b in enumerate(B)]
        at = lambda b, i: b[i] if 0 <= i < len(b) else 0
        A = [[at(b, i) for i in p] for b in B]
        A = [a if k == 0 or R.random() < .5 else a[:R.randint(0, n)] + [R.randint(-1, 1)] * R.choice([0, 0, 2]) for k, a in enumerate(A)]
        # A `p` that is too short reads 0 at its end.
        if R.random() < .3 and 0 in p:
            k = p.index(0)
            if k == n - 1:
                p = p[:-1]
        if R.random() < .3:
            p = p + [R.randint(-2, 7) for _ in range(R.randint(0, 3))]
        if p and R.random() < .3:
            p[R.randrange(len(p))] = R.randint(-1, n)
        yield A + B + [p]


for c in (1, 2, 3, 5):
    run(c, near(c), f"{c} columns, up to 6 rows, random", False)
