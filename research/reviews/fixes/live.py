#!/usr/bin/env python3
"""What `live` in SymExec.lean takes away from obligations, compared with a generator that keeps everything.

    live.py TROTH TROTHCK KEEPS_ALL FILE..      KEEPS_ALL is a trothck where `Stmt.walk` joins with `fun _ => true`

For each program, both must state the same obligations in the same order: function, label, kind and goal. The hypotheses of
the first must be those of the second without some, and what is missing must be about a logical variable that occurs
in nothing that is left, neither in the goal nor in a hypothesis. So nothing that could help is lost.
"""
import re, subprocess, sys, tempfile, os
from concurrent.futures import ThreadPoolExecutor

sys.setrecursionlimit(100000)
troth, new, full, *files = sys.argv[1:]


def parse(text):
    stack = [[]]
    for t in re.findall(r"[()]|[^\s()]+", text):
        if t == "(": stack.append([])
        elif t == ")": x = stack.pop(); stack[-1].append(tuple(x))
        else: stack[-1].append(t)
    return stack[0]


def variables(x, out):
    if isinstance(x, tuple):
        if len(x) == 2 and x[0] == "var": out.add(x[1])
        else:
            for y in x: variables(y, out)
    return out


def facts(p, under=()):
    """A hypothesis as single facts with the conditions around them, because a join puts what it finds in a tree."""
    if p[0] == "and": return facts(p[1], under) + facts(p[2], under)
    if p[0] == "imp": return facts(p[2], under + (p[1],))
    return [(under, p)]


def compare(file):
    p = subprocess.run([troth, "tree", file], capture_output=True, text=True)
    if p.returncode: return file, "doesn't compile", 0, 0, 0
    with tempfile.NamedTemporaryFile("w", suffix=".tree") as t:
        t.write(p.stdout); t.flush()
        a, b = (subprocess.run([c, "vcgen", t.name], capture_output=True, text=True) for c in (new, full))
    if a.returncode or b.returncode: return file, "no obligations", 0, 0, 0
    a, b = a.stdout.splitlines(), b.stdout.splitlines()  # one obligation in each line
    if len(a) != len(b): return file, "NUMBER of obligations", 0, 0, 0
    lost = kept = 0
    for x, y in zip(a, b):
        if x == y: continue
        (x,), (y,) = parse(x), parse(y)
        if x[:4] != y[:4] or x[5] != y[5] or x[6] != y[6]: return file, f"DIFFERENT {x[:4]} {y[:4]}", 0, 0, 0
        have, full_list, missing, i = [f for h in x[4] for f in facts(h)], [f for h in y[4] for f in facts(h)], [], 0
        for h in full_list:
            if i < len(have) and have[i] == h: i += 1
            else: missing.append(h)
        if i != len(have): return file, f"OTHER HYPOTHESES {x[:4]}", 0, 0, 0
        used = variables((x[4], x[5]), set())
        kept += i
        lost += len(missing)
        for _, h in missing:  # (hasty x _) or (eq x _)
            about = h[1]
            if about[0] != "var" or about[1] in used: return file, f"LOST {h} of {x[:4]}", 0, 0, 0
    return file, "", len(a), kept, lost


with ThreadPoolExecutor(4) as pool: rows = list(pool.map(compare, files))
bad = [r for r in rows if r[1] and r[1] != "doesn't compile"]
for r in bad[:10]: print(*r[:2])
print(f"{len(rows)} programs, {sum(r[1] != '' for r in rows)} without a comparison, {sum(r[2] for r in rows)} obligations, "
      f"{sum(r[3] for r in rows)} hypotheses in those that differ, {sum(r[4] for r in rows)} left out, {len(bad)} programs with a difference that matters")
sys.exit(bool(bad))
