#!/usr/bin/env python3
"""Usage: imported by statement.py, forged.py and others. `python3 core_eval.py` runs its own checks.

Terms, formulas and the statement of `permindex`, written from docs/specification/CORE.md and not from the code. Terms are nested tuples:
("lit", 3), ("var", 0), ("bvar", 0), ("add", a, b), ("len", a), ("sel", a, i), ("upd", a, i, v); tables are lists of terms.
"""
from collections import Counter


def tdiv(a, b):
    if b == 0:
        return 0
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


OPS = {"add": lambda a, b: a + b, "sub": lambda a, b: a - b, "mul": lambda a, b: a * b, "div": tdiv,
       "mod": lambda a, b: a - b * tdiv(a, b)}


def num(v):
    return v if isinstance(v, int) else 0


def arr(v):
    return v if isinstance(v, list) else []


def term(t, env, bound=()):
    """`bound` has the innermost index first. An integer used as an array is the empty one, an array used as an integer 0."""
    k = t[0]
    if k == "lit":
        return t[1]
    if k == "var":
        return env.get(t[1], 0)
    if k == "bvar":
        return bound[t[1]] if t[1] < len(bound) else 0
    if k in OPS:
        return OPS[k](num(term(t[1], env, bound)), num(term(t[2], env, bound)))
    a = arr(term(t[1], env, bound))
    if k == "len":
        return len(a)
    i = num(term(t[2], env, bound))
    if k == "sel":
        return a[i] if 0 <= i < len(a) else 0
    assert k == "upd"
    v = num(term(t[3], env, bound))
    return a[:i] + [v] + a[i + 1:] if 0 <= i < len(a) else a


def rows(table, env, bound=()):
    cols = [arr(term(t, env, bound)) for t in table]
    n = len(cols[0]) if cols else 0
    return Counter(tuple(c[i] if i < len(c) else 0 for c in cols) for i in range(n))


def form(p, env, bound=()):
    k = p[0]
    if k == "true":
        return True
    if k == "false":
        return False
    if k in ("le", "lt", "eq"):
        a, b = num(term(p[1], env, bound)), num(term(p[2], env, bound))
        return a <= b if k == "le" else a < b if k == "lt" else a == b
    if k == "aeq":
        return arr(term(p[1], env, bound)) == arr(term(p[2], env, bound))
    if k == "perm":
        return rows(p[1], env, bound) == rows(p[2], env, bound)
    if k == "not":
        return not form(p[1], env, bound)
    if k == "and":
        return form(p[1], env, bound) and form(p[2], env, bound)
    if k == "or":
        return form(p[1], env, bound) or form(p[2], env, bound)
    if k == "imp":
        return not form(p[1], env, bound) or form(p[2], env, bound)
    assert k == "all", p
    lo, hi = num(term(p[1], env, bound)), num(term(p[2], env, bound))
    return all(form(p[3], env, (i,) + tuple(bound)) for i in range(lo, hi))


def text(t):
    if isinstance(t, list):
        return text(t[0]) if len(t) == 1 else "(cols" + "".join(" " + text(c) for c in t) + ")"
    if t[0] == "lit":
        return str(t[1])
    if t[0] in ("true", "false"):
        return t[0]
    return "(" + " ".join([t[0]] + [str(x) if isinstance(x, int) else text(x) for x in t[1:]]) + ")"


def permindex(A, B, p):
    """The table row for `(permindex A B p)` in CORE.md."""
    a, b, k, zero = A[0], B[0], ("bvar", 0), ("lit", 0)
    i = ("sel", p, k)
    R = ("and", ("le", zero, i), ("lt", i, ("len", b)))
    for c, d in zip(A, B):
        R = ("and", R, ("eq", ("sel", c, k), ("sel", d, i)))
    twice = ("all", zero, ("len", a), ("all", zero, k, ("not", ("eq", ("sel", p, k), ("sel", p, ("bvar", 1))))))
    return ("imp", ("and", ("eq", ("len", a), ("len", b)), ("and", ("all", zero, ("len", a), R), twice)), ("perm", A, B))


if __name__ == "__main__":
    V = lambda n: ("var", n)
    env = {0: [1, 2], 1: [2, 1], 2: [1, 0], 3: [5], 4: [1, 1]}
    assert form(("perm", [V(0)], [V(1)]), env) and not form(("perm", [V(0)], [V(4)]), env)
    assert form(("perm", [V(0), V(1)], [V(1), V(0)]), env) and not form(("perm", [V(0), V(0)], [V(0), V(1)]), env)
    # The example at the end of the lemmas in CORE.md.
    assert rows([V(0), V(3)], env) == Counter([(1, 5), (2, 0)])
    assert term(("div", ("lit", -7), ("lit", 2)), {}) == -3 and term(("mod", ("lit", -7), ("lit", 2)), {}) == -1
    assert term(("sel", ("upd", V(0), ("lit", 1), ("lit", 9)), ("lit", 1)), env) == 9
    s = permindex([V(0)], [V(1)], V(2))
    assert form(s[1], env) and form(s, env)
    assert not form(permindex([V(0)], [V(4)], V(2))[1], env)
    print("ok")
