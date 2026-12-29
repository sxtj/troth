#!/usr/bin/env python3
"""Checks the output of simplex_dump.rs on standard input with exact arithmetic.

An answer of `Rat` must be the exact result, reduced, with a positive denominator. `mul` may overflow only if the result
doesn't fit. A model of `Simplex` must satisfy every constraint, and the multipliers of a conflict must give a
contradiction. So every answer but an overflow is checked completely.
"""
import sys
from collections import Counter
from fractions import Fraction as Q

LO, HI = -2**127, 2**127 - 1
seen, bad = Counter(), Counter()


def wrong(kind, line):
    bad[kind] += 1
    if bad[kind] <= 3: print("WRONG", kind, line)


def number(op, line, answer, exact):
    n, d = answer.split()
    if n == "-":
        fits = LO <= exact.numerator <= HI and exact.denominator <= HI
        seen[f"{op} overflow, " + ("though the result fits" if fits else "result doesn't fit")] += 1
        if op == "mul" and fits: wrong("mul overflow", line)
        return
    seen[op] += 1
    if (int(n), int(d)) != (exact.numerator, exact.denominator): wrong(op, line)


facts, marks, n = {}, [], 0
for line in sys.stdin:
    k, _, rest = line.rstrip("\n").partition(" ")
    if k == "R":
        args, add, mul, div, sub, order, floor = rest.split(" | ")
        a, b, c = (Q(int(p), int(q)) for p, q in zip(args.split()[::2], args.split()[1::2]))
        number("add_mul", line, add, a + b * c)
        number("mul", line, mul, a * b)
        if b: number("div", line, div, a / b)
        number("sub", line, sub, a - b)
        if order != "-" and int(order) != (a > b) - (a < b): wrong("cmp", line)
        if int(floor) != a.numerator // a.denominator: wrong("floor", line)
    elif k == "N": facts, marks, n = {}, [], int(rest)
    elif k == "M": marks.append(dict(facts))
    elif k == "U": facts = marks.pop()
    elif k == "A":
        f, c, eq, *form = map(int, rest.split())
        facts[f] = (c, eq, dict(zip(form[::2], form[1::2])))
    elif k == "V":
        seen["model"] += 1
        v = rest.split()
        v = [Q(int(p), int(q)) for p, q in zip(v[::2], v[1::2])]
        for c, eq, form in facts.values():
            e = c + sum(m * v[x] for x, m in form.items())
            if e < 0 or eq and e: wrong("model", f"{facts} {v}"); break
    elif k == "F":
        seen["conflict"] += 1
        m = list(map(int, rest.split()))
        total, atoms = 0, [0] * n
        for f, w in zip(m[::2], m[1::2]):
            if f not in facts: wrong("conflict uses a fact that is gone", line); break
            c, eq, form = facts[f]
            if w < 0 and not eq: wrong("negative multiplier", line)
            total += w * c
            for x, j in form.items(): atoms[x] += w * j
        else:
            if any(atoms) or total >= 0: wrong("conflict", f"{facts} {line}")
    elif k == "E": seen["simplex: " + rest] += 1
print(dict(seen))
print("wrong:", dict(bad))
sys.exit(bool(bad) or not seen)
