#!/usr/bin/env python3
"""Writes a cache that somebody made on purpose, from a real one.

    hostile.py REAL OUT KIND SIZE..

    newlines MB      empty lines
    numbers MB       lines with nothing but a number, all different
    invalid MB       bytes that aren't UTF-8
    inst B T         for each goal: assume `forall` with B uses of its variable, and put in a term with T numbers
    add DEPTH LINES  LINES for each goal, with a sum that is nested DEPTH deep
    long MB          one line for the most common goal, with a certificate of that size that doesn't hold
    bloated N        every sum of every certificate has all its parts N times. All of them hold
    atoms N          `(lin (0 1))` for a goal that it proves, below a `split` about N different numbers. It holds, and is slow in Lean
    deep DEPTH LINES like `add`, only for the most common goal
    slow N GOALS     for the GOALS most common goals: N steps, each of which copies a large formula
"""
import re, sys
from collections import Counter

real, out, kind, *sizes = sys.argv[1:]
sizes = [int(x) for x in sizes]
HEADER = "troth cache 1\n"
lines = open(real).read().splitlines()[1:]
# One goal for each shape. Its variables pair with any.
goals = {}
for l in lines:
    goal, fresh = l.split(";")[:2]
    goals.setdefault(goal.split(" ")[0], f"{goal};{fresh};")
common = [g for g, _ in Counter(l.split(";")[0].split(" ")[0] for l in lines).most_common()]


def tree(op, leaf, n):
    return leaf if n == 1 else f"({op} {tree(op, leaf, n // 2)} {tree(op, leaf, n - n // 2)})"


if kind == "newlines":
    text = HEADER + "\n" * ((sizes[0] << 20) - len(HEADER))
elif kind == "numbers":
    parts, size, i = [HEADER], len(HEADER), 0
    while size < sizes[0] << 20:
        parts.append(f"{i}\n")
        size += len(parts[-1])
        i += 1
    text = "".join(parts)[: sizes[0] << 20]
elif kind == "invalid":
    open(out, "wb").write(HEADER.encode() + b"\xff" * ((sizes[0] << 20) - len(HEADER)))
    sys.exit()
elif kind == "inst":
    cert = f"(split (all 0 1 {tree('and', '(eq (bvar 0) 0)', sizes[0])}) (inst 1 {tree('add', '0', sizes[1])} (lin)) (lin))"
    text = HEADER + "".join(f"{g}{cert}\n" for g in goals.values())
elif kind == "atoms":
    def total(lo, hi):
        mid = (lo + hi) // 2
        return f"(sel (var 0) {lo})" if hi - lo == 1 else f"(add {total(lo, mid)} {total(mid, hi)})"
    t = total(0, sizes[0])
    head = next(l for l in lines if l.endswith(";(lin (0 1))") and l.count(";") == 2).rsplit(";", 1)[0]
    text = HEADER + f"{head};(split (le {t} {t}) (lin (0 1)) (lin (1 1)))\n"
elif kind in ("add", "deep"):
    d = sizes[0]
    if kind == "deep":
        goals = {common[0]: goals[common[0]]}
    text = HEADER + "".join(
        f"{g}(lem (aeqrefl {'(add ' * d}{i}{' 0)' * d}) (lin))\n" for g in goals.values() for i in range(sizes[1]))
elif kind == "long":
    n = (sizes[0] << 20) // 6
    text = HEADER + goals[common[0]] + "(lin" + " (0 1)" * n + ")\n"
elif kind == "bloated":
    # A sum that is a contradiction still is one if all of it is taken N times.
    bloat = lambda m: "(lin" + m[1] * sizes[0] + ")"
    text = HEADER + "".join(re.sub(r"\(lin((?: \(\d+ -?\d+\))+)\)", bloat, l) + "\n" for l in lines)
elif kind == "slow":
    n, count = sizes
    big = tree("and", "true", 4096)
    cert = f"(split {big} {'(expand 1 ' * n}(lin){')' * n} (lin))"
    text = HEADER + "".join(f"{goals[g]}{cert}\n" for g in common[:count])
open(out, "w").write(text)
