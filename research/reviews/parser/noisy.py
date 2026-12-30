"""Obligations of shapes.py among many other facts about the same arrays: noisy.py FIRST COUNT MOST > FILE"""
import random, sys
from shapes import ob, v
def noise(r):
    i = lambda: r.choice(["(bvar 0)", "(bvar 1)", f"(add (bvar 0) {r.choice([1, -1])})", v(r.randint(10, 16)), f"(sel {v(2)} (bvar 0))"])
    t = lambda: r.choice([v(r.randint(10, 14)), str(r.randint(-2, 9)), f"(sel {v(r.randrange(3))} {i()})", f"(add (sel {v(r.randrange(3))} {i()}) {v(r.randint(10, 14))})", f"(mul (sel {v(r.randrange(3))} {i()}) {v(r.randint(10, 14))})"])
    c = lambda: f"({r.choice(['lt', 'le', 'lt', 'eq'])} {t()} {t()})"
    f = lambda d: c() if d == 0 else f"({r.choice(['or', 'or', 'imp', 'and'])} {f(d - 1)} {f(d - 1)})"
    k = r.random()
    if k < .35: return f"(all 0 {v(20)} {f(2)})".replace("(bvar 1)", "(bvar 0)")
    if k < .7: return f"(all 0 {v(20)} (all 0 {v(20)} {f(2)}))"
    return f(2).replace("(bvar 0)", v(15)).replace("(bvar 1)", v(16))
first, count, most = map(int, sys.argv[1:])
for s in range(first, first + count):
    r = random.Random(s); text = ob(r)
    print(text.replace("(ob 0 0 shape (", "(ob 0 0 shape (" + " ".join(noise(r) for _ in range(r.randint(most // 4, most))) + " ", 1))
