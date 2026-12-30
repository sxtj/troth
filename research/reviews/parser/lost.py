"""Obligations in which a claim about all elements follows from two facts of the same shape together, among facts of other shapes about the same arrays.
474b87d had a search with only the facts of the same shape. lost.py DIR"""
import sys
v = lambda i: f"(var {i})"; sel = lambda a, i: f"(sel {v(a)} {i})"
def ob(hyps, goal): return f"(ob 0 0 hand ({' '.join(hyps)}) {goal} ())\n"
N = v(9)
def base(reads): return [f"(eq (len {v(a)}) {N})" for a in range(3)] + [f"(le 0 {v(20 + i)})" for i in range(reads)] + [f"(lt {v(20 + i)} {N})" for i in range(reads)] + [f"(le {sel(i % 3, v(20 + i))} {v(60 + i)})" for i in range(reads)]
def noise(n): return [f"(all 0 {N} (all 0 {N} (or (lt {sel(m % 3, '(bvar 1)')} (add {sel((m + 1) % 3, '(bvar 0)')} {v(100 + m)})) (or (lt {sel((m + 1) % 3, '(bvar 1)')} {v(200 + m)}) (eq {sel((m + 2) % 3, '(bvar 0)')} {v(300 + m)})))))" for m in range(n)]
O = {}
for reads in (4, 10, 20):
    for n in (2, 10, 30):
        # a <= b and b <= c, so a <= c.
        le = lambda a, b: f"(all 0 {N} (le {sel(a, '(bvar 0)')} {sel(b, '(bvar 0)')}))"
        O[f"chain-{reads}-{n}"] = ob(base(reads) + noise(n) + [le(0, 1), le(1, 2)], le(0, 2))
        # The same with a case in it.
        orr = lambda a, b: f"(all 0 {N} (or (lt (bvar 0) {v(10)}) (le {sel(a, '(bvar 0)')} {sel(b, '(bvar 0)')})))"
        O[f"case-{reads}-{n}"] = ob(base(reads) + noise(n) + [orr(0, 1), orr(1, 2)], orr(0, 2))
        # The claim from one fact, which is what same.rs does.
        O[f"one-{reads}-{n}"] = ob(base(reads) + noise(n) + [orr(0, 1), f"(eq {v(1)} {v(1)})"], f"(all 0 {N} (or (lt (bvar 0) {v(10)}) (le {sel(0, '(bvar 0)')} (add {sel(1, '(bvar 0)')} 1))))")
for k, t in O.items(): open(f"{sys.argv[1]}/{k}.obs", "w").write(t)
# The same among cases that a search can't finish: P pigeons in P - 1 holes.
def nest(f, n, x):
    for i in range(n): x = f(x, i)
    return x
def pigeons(n, base):
    x = lambda i, j: f"(eq {v(base + i)} {j})"
    return [nest(lambda p, j: f"(or {p} {x(i, j + 1)})", n - 2, x(i, 0)) for i in range(n)] + [f"(not (eq {v(base + i)} {v(base + j)}))" for i in range(n) for j in range(i)]
le = lambda a, b, c=0: f"(all 0 {N} (le {sel(a, '(bvar 0)')} (add {sel(b, '(bvar 0)')} {c})))"
orr = lambda a, b, c=0: f"(all 0 {N} (or (lt (bvar 0) {v(10)}) (le {sel(a, '(bvar 0)')} (add {sel(b, '(bvar 0)')} {c}))))"
for p in (6, 8, 9, 11):
    for name, f in (("chain", le), ("case", orr)):
        O[f"p{p}-{name}-two"] = ob(base(4) + pigeons(p, 500) + [f(0, 1), f(1, 2)], f(0, 2))
        O[f"p{p}-{name}-one"] = ob(base(4) + pigeons(p, 500) + [f(0, 1)], f(0, 1, 1))
        O[f"p{p}-{name}-element"] = ob(base(4) + pigeons(p, 500) + [f(0, 1), f"(le {sel(0, v(8))} {sel(1, v(8))})", f"(eq {v(7)} (add {N} 1))", f"(eq {v(8)} {N})"], f(0, 1).replace(N, v(7), 1))
for k, t in O.items():
    if k[0] == "p": open(f"{sys.argv[1]}/{k}.obs", "w").write(t)
