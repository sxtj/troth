"""Random obligations as loops give them: a claim about the elements of an array, facts that say nearly the same about others, and links between them.
    shapes.py FIRST COUNT > FILE"""
import random, sys
v = lambda i: f"(var {i})"
def ob(r):
    cmp = lambda a, b: f"({r.choice(['le', 'lt', 'eq'])} {a} {b})"
    small = lambda: r.choice([v(r.randint(10, 14)), str(r.randint(-2, 9)), f"(add {v(r.randint(10, 14))} {r.choice([1, -1])})"])
    def form(d):
        k = r.random()
        if d == 0 or k < .25: return ("cmp", r.choice(["le", "lt", "eq"]), r.randrange(3), r.random() < .3, r.randint(0, 9))
        if k < .85: return (r.choice(["and", "or", "imp", "not"] if d > 1 else ["and", "or", "imp"]), form(d - 1), form(d - 1))
        return ("all", form(d - 1))
    # What a claim says about element `i` of array `a`, with `w` in some places. `x` is how many quantifiers are around it.
    def say(f, a, i, w, depth=0):
        if f[0] == "cmp":
            s = f"(sel {v(a)} {i(depth)})"; o = str(f[4]) if f[3] else [w, i(depth), f"(bvar 0)" if depth > 1 else w][f[2]]
            return f"({f[1]} {s} {o})" if f[4] % 2 else f"({f[1]} {o} {s})"
        if f[0] == "not": return f"(not {say(f[1], a, i, w, depth)})"
        if f[0] == "all": return f"(all 0 {v(20)} {say(f[1], a, i, w, depth + 1)})"
        return f"({f[0]} {say(f[1], a, i, w, depth)} {say(f[2], a, i, w, depth)})"
    f = form(r.randint(1, 4)); bound = lambda depth: f"(bvar {depth})"
    hyps, n = [], v(20)
    def every(a, lo, hi, w):
        s = say(f, a, bound, w)
        if r.random() < .2: s = f"(imp {cmp('(bvar 0)', small())} {s})"
        s = f"(all {lo} {hi} {s})"
        if r.random() < .15: s = f"(imp {cmp(small(), small())} {s})"
        if r.random() < .15: s = f"(and {cmp(small(), small())} {s})"
        return s
    w = [v(r.randint(10, 12)) for _ in range(3)]
    if r.random() < .8: hyps.append(every(0, 0, v(15), w[0]))
    if r.random() < .8: hyps.append(say(f, 0, lambda depth: v(15), w[1]))
    for _ in range(r.randint(0, 3)): hyps.append(every(r.randrange(3), r.choice(["0", v(16)]), r.choice([v(15), v(16), n]), r.choice(w)))
    if r.random() < .6: hyps.append(f"(all 0 {r.choice([v(15), n, f'(add {v(15)} 1)'])} (eq (sel {v(1)} (bvar 0)) (sel {v(0)} (bvar 0))))")
    if r.random() < .3: hyps.append(f"(aeq {v(1)} (upd {v(0)} {v(15)} {small()}))")
    for _ in range(r.randint(0, 4)): hyps.append(cmp(small(), small()))
    hyps += [f"(eq {w[0]} {w[1]})", f"(le 0 {v(15)})", f"(lt {v(15)} {n})", f"(eq (len {v(0)}) {n})", f"(eq (len {v(1)}) {n})"]
    r.shuffle(hyps)
    return f"(ob 0 0 shape ({' '.join(hyps)}) {every(r.choice([0, 1, 1]), 0, r.choice([f'(add {v(15)} 1)', v(15), n]), r.choice(w))} ())"
if __name__ == "__main__":
    for s in range(int(sys.argv[1]), int(sys.argv[1]) + int(sys.argv[2])): print(ob(random.Random(s)))
