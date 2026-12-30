"""Obligations for `same.rs`. sameobs.py DIR: one file for each."""
import sys
v = lambda i: f"(var {i})"
def ob(hyps, goal): return f"(ob 0 0 hand ({' '.join(hyps)}) {goal} ())\n"
def tree(op, xs): return xs[0] if len(xs) == 1 else f"({op} {tree(op, xs[:len(xs) // 2])} {tree(op, xs[len(xs) // 2:])})"
sel = lambda a, i="(bvar 0)": f"(sel {v(a)} {i})"
O = {}
# Facts that say the claim, each for elements between bounds that nobody knows. Each could be the one, so `with` tries every subset of them.
for n in (4, 8, 12, 16, 20, 24, 40, 100, 1000):
    for size in (1, 100, 1000, 5000):
        if n * size > 200000: continue
        big = tree("add", [v(1000 + j) for j in range(size)])
        body = f"(and (le 0 {sel(0)}) (le {sel(0)} {big}))"
        O[f"subsets-{n}-{size}"] = ob([f"(all {v(100 + 2 * i)} {v(101 + 2 * i)} {body})" for i in range(n)], f"(all 0 {v(1)} {body})")
# The same with premises that aren't bounds, and with claims that differ, so that each needs a search.
for n in (8, 16, 24, 100):
    O[f"premises-{n}"] = ob([f"(all 0 {v(1)} (imp (lt {v(100 + i)} {i}) (or (le {v(200 + i)} {sel(0)}) (eq {sel(0)} {i}))))" for i in range(n)], f"(all 0 {v(1)} (or (le {v(99)} {sel(0)}) (eq {sel(0)} 7)))")
    O[f"imps-{n}"] = ob([f"(imp (lt {v(100 + i)} {i}) (all 0 {v(1)} (or (le {v(200 + i)} {sel(0)}) (eq {sel(0)} {i}))))" for i in range(n)], f"(all 0 {v(1)} (or (le {v(99)} {sel(0)}) (eq {sel(0)} 7)))")
# Deep and wide claims.
def nest(f, n, x):
    for i in range(n): x = f(x, i)
    return x
for d in (100, 450, 900):
    deep = lambda last: nest(lambda p, i: f"(and (le {sel(0)} {v(10 + i)}) {p})", d, f"(le {sel(1)} {last})")
    O[f"deep-{d}"] = ob([f"(all 0 {v(1)} {deep(v(5))})", f"(le {v(5)} {v(6)})"], f"(all 0 {v(1)} {deep(v(6))})")
    alls = lambda last: nest(lambda p, i: f"(all 0 {v(2)} (or (lt {v(3)} (bvar 0)) {p}))", d // 2, f"(le (sel {v(1)} (bvar 0)) {last})")
    O[f"alls-{d}"] = ob([alls(v(5)), f"(le {v(5)} {v(6)})"], alls(v(6)))
    ors = lambda last: nest(lambda p, i: f"({'or' if i % 2 else 'and'} (le {sel(0)} {v(10 + i)}) {p})", d, f"(le {sel(1)} {last})")
    O[f"mixed-{d}"] = ob([f"(all 0 {v(1)} {ors(v(5))})", f"(le {v(5)} {v(6)})"], f"(all 0 {v(1)} {ors(v(6))})")
for w in (100, 1000, 5000):
    wide = lambda last: tree("and", [f"(le {sel(0)} {v(10 + i)})" for i in range(w)] + [f"(le {sel(1)} {last})"])
    O[f"wide-{w}"] = ob([f"(all 0 {v(1)} {wide(v(5))})", f"(le {v(5)} {v(6)})"], f"(all 0 {v(1)} {wide(v(6))})")
    wideor = lambda last: tree("or", [f"(le {sel(0)} {v(10 + i)})" for i in range(w)] + [f"(le {sel(1)} {last})"])
    O[f"wideor-{w}"] = ob([f"(all 0 {v(1)} {wideor(v(5))})", f"(le {v(5)} {v(6)})"], f"(all 0 {v(1)} {wideor(v(6))})")
# Many facts of the same shape that don't help.
for n in (100, 1000, 4000):
    O[f"many-{n}"] = ob([f"(all 0 {v(1)} (or (lt {sel(10 + i)} 0) (lt 5 {sel(10 + i)})))" for i in range(n)], f"(all 0 {v(1)} (or (lt {sel(5)} 0) (lt 5 {sel(5)})))")
    O[f"many-last-{n}"] = ob([f"(all 0 {v(1)} (or (lt {sel(10 + i)} 0) (lt 5 {sel(10 + i)})))" for i in range(n)], f"(all 0 {v(1)} (or (lt {sel(9 + n)} 0) (lt 5 {sel(9 + n)})))")
for k, t in O.items(): open(f"{sys.argv[1]}/{k}.obs", "w").write(t)
