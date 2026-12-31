"""A small copy of the Troth language: random contracts and bodies, how they are written, and what they mean.

    from lang import *        (a library for pairs.py, there is nothing to run)

It was written from LANGUAGE_SPEC.md and shares no code with `troth`. Expressions are nested tuples. Integers in contracts are
unbounded, and an index out of bounds sets `State.oob` and is a zero, as in the specification.
"""
import itertools, random

INTS = {"i8": (-128, 127), "u8": (0, 255), "i64": (-(2**63), 2**63 - 1), "u64": (0, 2**64 - 1)}
BOOL = ("bool",)


def I(name):
    return ("int", name)


class World:
    """What a file defines beside its functions."""

    def __init__(self):
        self.structs, self.enums, self.consts, self.specs = {}, {}, {}, {}

    def copy(self):
        w = World()
        w.structs, w.enums, w.consts, w.specs = dict(self.structs), dict(self.enums), dict(self.consts), dict(self.specs)
        return w


class Elem:
    """The type of the elements in an index. No tuple, because it is no expression."""

    def __init__(self, t):
        self.t = t

    def __eq__(self, other):
        return isinstance(other, Elem) and self.t == other.t

    def __hash__(self):
        return hash(self.t)


class State:
    oob = False
    steps = 0
    # In code, integers have a width.
    code = False


class Fault(Exception):
    pass


class TooLong(Exception):
    pass


def show(t):
    k = t[0]
    if k == "bool":
        return "bool"
    if k in ("int", "struct", "enum"):
        return t[1]
    if k == "arr":
        return f"[{show(t[1])}]"
    return "(" + ", ".join(map(show, t[1])) + ")"


def fields(t, w):
    """Of a struct or tuple: how to write each one, and its type."""
    if t[0] == "struct":
        return list(w.structs[t[1]])
    if t[0] == "tuple":
        return [(str(i), u) for i, u in enumerate(t[1])]
    return []


def zero(t, w):
    k = t[0]
    if k == "bool":
        return False
    if k == "int":
        return 0
    if k == "arr":
        return ()
    if k == "enum":
        return (0, tuple(zero(u, w) for u in w.enums[t[1]][0][1]))
    return tuple(zero(u, w) for _, u in fields(t, w))


def value(t, w, r, near=()):
    """A random value, small in most cases."""
    k = t[0]
    if k == "bool":
        return r.random() < 0.5
    if k == "int":
        lo, hi = INTS[t[1]]
        x = r.random()
        n = r.choice([lo, hi]) if x < 0.04 else r.choice(near) + r.randint(-1, 1) if near and x < 0.35 else r.randint(-3, 5) if x < 0.8 else r.randint(-4, 10)
        return max(lo, min(hi, n))
    if k == "arr":
        return tuple(value(t[1], w, r, near) for _ in range(r.choice([0, 1, 1, 2, 2, 3, 3, 5, 8])))
    if k == "enum":
        i = r.randrange(len(w.enums[t[1]]))
        return (i, tuple(value(u, w, r, near) for u in w.enums[t[1]][i][1]))
    return tuple(value(u, w, r, near) for _, u in fields(t, w))


def fits(v, t, w):
    k = t[0]
    if k == "bool":
        return isinstance(v, bool)
    if k == "int":
        return isinstance(v, int) and not isinstance(v, bool) and INTS[t[1]][0] <= v <= INTS[t[1]][1]
    if k == "arr":
        return isinstance(v, tuple) and all(fits(x, t[1], w) for x in v)
    if k == "enum":
        return isinstance(v, tuple) and all(fits(x, u, w) for x, u in zip(v[1], w.enums[t[1]][v[0]][1]))
    return isinstance(v, tuple) and all(fits(x, u, w) for x, (_, u) in zip(v, fields(t, w)))


# Meaning. env: ("in", name), ("final", name), ("result",) and ("b", name) for bound names.

CMP = {"<": lambda a, b: a < b, "<=": lambda a, b: a <= b, ">": lambda a, b: a > b, ">=": lambda a, b: a >= b, "==": lambda a, b: a == b, "!=": lambda a, b: a != b}


def quot(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def typed(e):
    """Whether something in an integer expression says which type it has. Literals don't, and then it is `i64`, whatever `Gen` had in mind."""
    return {"lit": lambda: False, "bin": lambda: typed(e[2]) or typed(e[3]), "ite": lambda: typed(e[2]) or typed(e[3])}.get(e[0], lambda: True)()


def as_i64(e):
    if e[0] == "bin":
        return (*e[:2], as_i64(e[2]), as_i64(e[3]), "i64")
    return (*e[:2], as_i64(e[2]), as_i64(e[3])) if e[0] == "ite" else e


def ev(e, env, w, st):
    st.steps += 1
    if st.steps > 20000:
        raise TooLong
    k = e[0]
    if k == "lit":
        return e[1]
    if k in ("in", "final", "result", "b"):
        return env[e]
    if k == "const":
        return w.consts[e[1]][1]
    if k == "cmp":
        x, y = e[2:4]
        if st.code and not typed(x) and not typed(y):
            x, y = as_i64(x), as_i64(y)
        return CMP[e[1]](ev(x, env, w, st), ev(y, env, w, st))
    if k == "same":
        return ev(e[1], env, w, st) == ev(e[2], env, w, st)
    if k == "not":
        return not ev(e[1], env, w, st)
    if k == "and":
        return ev(e[1], env, w, st) and ev(e[2], env, w, st)
    if k == "or":
        return ev(e[1], env, w, st) or ev(e[2], env, w, st)
    if k == "imp":
        return not ev(e[1], env, w, st) or ev(e[2], env, w, st)
    if k == "bin":
        a, b = ev(e[2], env, w, st), ev(e[3], env, w, st)
        n = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: quot(a, b), "%": lambda: a - b * quot(a, b)}[e[1]]()
        if st.code and not INTS[e[4]][0] <= n <= INTS[e[4]][1]:
            raise Fault("overflow")
        return n
    if k == "ite":
        return ev(e[2] if ev(e[1], env, w, st) else e[3], env, w, st)
    if k == "field":
        return ev(e[1], env, w, st)[e[2]]
    if k == "len":
        return len(ev(e[1], env, w, st))
    if k == "idx":
        a, i = ev(e[1], env, w, st), ev(e[2], env, w, st)
        if 0 <= i < len(a):
            return a[i]
        st.oob = True
        if st.code:
            raise Fault("bounds")
        return zero(e[3].t, w)
    if k in ("all", "ex"):
        lo, hi = ev(e[2], env, w, st), ev(e[3], env, w, st)
        if hi - lo > 300:
            raise TooLong
        # Every value counts, because an index can be wrong for any of them.
        got = [ev(e[4], {**env, ("b", e[1]): n}, w, st) for n in range(lo, hi)]
        return all(got) if k == "all" else any(got)
    if k == "perm":
        a, b = ev(e[1], env, w, st), ev(e[2], env, w, st)
        return sorted(a) == sorted(b)
    if k == "call":
        params, _, body = w.specs[e[1]]
        args = [ev(a, env, w, st) for a in e[2]]
        return ev(body, {("b", p): a for (p, _), a in zip(params, args)}, w, st)
    if k == "match":
        i, vals = ev(e[1], env, w, st)
        for (v, names, body) in e[3]:
            if v is None or v == i:
                return ev(body, {**env, **{("b", n): x for n, x in zip(names, vals)}}, w, st)
    if k in ("struct", "tuple"):
        return tuple(ev(a, env, w, st) for a in e[-1])
    if k == "variant":
        return (e[2], tuple(ev(a, env, w, st) for a in e[3]))
    raise KeyError(k)


# How it is written

def pr(e, w, muts=frozenset(), old=True):
    """`muts` are the parameters that need `old(..)` in `ensures`."""
    p = lambda x: pr(x, w, muts, old)
    k = e[0]
    if k == "lit":
        return str(e[1]).lower() if isinstance(e[1], bool) else str(e[1]) if e[1] >= 0 else f"({e[1]})"
    if k == "in":
        return f"old({e[1]})" if old and e[1] in muts else e[1]
    if k in ("b", "const"):
        return e[1]
    if k == "final":
        return f"final({e[1]})"
    if k == "result":
        return "result"
    if k in ("cmp", "bin"):
        return f"({p(e[2])} {e[1]} {p(e[3])})"
    if k == "same":
        return f"({p(e[1])} == {p(e[2])})"
    if k == "not":
        return f"(!{p(e[1])})"
    if k in ("and", "or", "imp"):
        return f"({p(e[1])} {dict(zip(('and', 'or', 'imp'), ('&&', '||', '==>')))[k]} {p(e[2])})"
    if k == "ite":
        return f"(if {p(e[1])} {{ {p(e[2])} }} else {{ {p(e[3])} }})"
    if k == "field":
        return f"{p(e[1])}.{e[3]}"
    if k == "len":
        return f"{p(e[1])}.len()"
    if k == "idx":
        return f"{p(e[1])}[{p(e[2])}]"
    if k in ("all", "ex"):
        return f"({'forall' if k == 'all' else 'exists'} {e[1]} in {p(e[2])}..{p(e[3])}: {p(e[4])})"
    if k == "perm":
        return f"permutation({p(e[1])}, {p(e[2])})"
    if k == "call":
        return f"{e[1]}({', '.join(map(p, e[2]))})"
    if k == "match":
        arms = []
        for (v, names, body) in e[3]:
            pat = "_" if v is None else f"{e[2]}::{w.enums[e[2]][v][0]}" + (f"({', '.join(names)})" if names else "")
            arms.append(f"{pat} => {p(body)}")
        return f"(match {p(e[1])} {{ {', '.join(arms)} }})"
    if k == "struct":
        return f"({e[1]} {{ {', '.join(f'{f}: {p(a)}' for (f, _), a in zip(w.structs[e[1]], e[2]))} }})"
    if k == "tuple":
        return f"({', '.join(map(p, e[1]))})"
    if k == "variant":
        return f"{e[1]}::{w.enums[e[1]][e[2]][0]}" + (f"({', '.join(map(p, e[3]))})" if e[3] else "")
    raise KeyError(k)


def lit(v, t, w):
    """An expression with this value. Arrays only work in code."""
    k = t[0]
    if k in ("bool", "int"):
        return ("lit", v)
    if k == "enum":
        return ("variant", t[1], v[0], tuple(lit(x, u, w) for x, u in zip(v[1], w.enums[t[1]][v[0]][1])))
    parts = tuple(lit(x, u, w) for x, (_, u) in zip(v, fields(t, w)))
    return ("struct", t[1], parts) if k == "struct" else ("tuple", parts)


def dummy(t, w):
    """Any value, as text of code."""
    if t[0] == "arr":
        return f"[{dummy(t[1], w)}; 0]"
    if t[0] == "enum":
        name, tys = w.enums[t[1]][0]
        return f"{t[1]}::{name}" + (f"({', '.join(dummy(u, w) for u in tys)})" if tys else "")
    if t[0] == "struct":
        return f"({t[1]} {{ {', '.join(f'{f}: {dummy(u, w)}' for f, u in w.structs[t[1]])} }})"
    if t[0] == "tuple":
        return "(" + ", ".join(dummy(u, w) for u in t[1]) + ")"
    return "false" if t[0] == "bool" else "0"


# Random expressions

class Gen:
    count = itertools.count()

    def __init__(self, w, r, roots, code=False):
        self.w, self.r, self.roots, self.code = w, r, roots, code

    def under(self, *roots):
        g = Gen(self.w, self.r, self.roots + list(roots), self.code)
        return g

    def fresh(self, c):
        return f"{c}_{next(Gen.count)}"

    def parts(self):
        """Everything that can be read without an index."""
        out = []
        todo = list(self.roots)
        while todo:
            e, t = todo.pop()
            out.append((e, t))
            todo += [(("field", e, i, f), u) for i, (f, u) in enumerate(fields(t, self.w))]
        return out

    def of(self, test):
        return [p for p in self.parts() if test(p[1])]

    def int(self, d, ty=None):
        r = self.r
        want = (lambda t: t[0] == "int") if ty is None else (lambda t: t == I(ty))
        leaves = [e for e, _ in self.of(want)]
        small = lambda: ("lit", r.randint(0 if ty and ty[0] == "u" else -2, 4))
        arith = ty in (None, "i64", "u64")
        x = r.random()
        if d <= 0 or x < 0.35 or not arith and x < 0.8:
            consts = [("const", c) for c, (t, _) in self.w.consts.items() if ty in (None, t)]
            pool = leaves * 3 + consts
            return r.choice(pool) if pool and r.random() < 0.8 else small()
        a = self.int(d - 1, ty)
        if x < 0.6:
            op = r.choice("+-") if ty != "u64" else "+"
            return ("bin", op, a, self.int(d - 1, ty), ty)
        if x < 0.68:
            return ("bin", "*", a, ("lit", r.randint(0, 3)), ty) if self.code or r.random() < 0.7 else ("bin", "*", a, self.int(d - 1, ty), ty)
        if x < 0.72:
            return ("bin", r.choice("/%"), a, ("lit", r.randint(1, 3)), ty)
        if self.code and x < 0.78:
            return self.match(d, lambda g: g.int(0, ty)) or a
        if self.code and x < 0.88:
            arrays, at = self.of(lambda t: t == ("arr", I(ty))), self.of(lambda t: t == I("u64"))
            if arrays and at:
                e, i = r.choice(arrays)[0], r.choice(at)[0]
                return ("ite", ("cmp", "<", i, ("len", e)), ("idx", e, i, Elem(I(ty))), a)
        if x < 0.85 or self.code:
            return ("ite", self.bool(d - 1), a, self.int(d - 1, ty))
        arrays = self.of(lambda t: t[0] == "arr")
        if arrays and x < 0.92:
            return ("len", r.choice(arrays)[0])
        return self.call(lambda t: t[0] == "int", d) or self.match(d, lambda g: g.int(d - 1)) or a

    def call(self, test, d):
        names = [n for n, (_, ret, _) in self.w.specs.items() if test(ret)]
        if self.code or not names:
            return None
        n = self.r.choice(names)
        args = [self.val(t, d - 1) for _, t in self.w.specs[n][0]]
        return None if None in args else ("call", n, tuple(args))

    def match(self, d, body):
        enums = self.of(lambda t: t[0] == "enum")
        if not enums:
            return None
        e, t = self.r.choice(enums)
        arms = []
        variants = self.w.enums[t[1]]
        for i, (_, tys) in enumerate(variants):
            if i and i == len(variants) - 1 and self.r.random() < 0.4:
                arms.append((None, (), body(self)))
                break
            names = tuple(self.fresh("m") for _ in tys)
            arms.append((i, names, body(self.under(*[(("b", n), u) for n, u in zip(names, tys)]))))
        return ("match", e, t[1], tuple(arms))

    def bool(self, d):
        r = self.r
        x = r.random()
        if d <= 0 or x < 0.3:
            leaves = self.of(lambda t: t == BOOL)
            if leaves and r.random() < 0.3:
                return r.choice(leaves)[0]
            ty = None if not self.code else r.choice(["i64", "i64", "u64", "u8"])
            return ("cmp", r.choice(["<", "<=", "==", "!=", ">", ">="]), self.int(d - 1, ty), self.int(d - 1, ty))
        if x < 0.5:
            return (r.choice(["and", "or"] if self.code else ["and", "or", "imp", "imp"]), self.bool(d - 1), self.bool(d - 1))
        if x < 0.56 or self.code:
            return ("not", self.bool(d - 1))
        arrays = self.of(lambda t: t[0] == "arr")
        if arrays and x < 0.75:
            a, t = r.choice(arrays)
            if r.random() < 0.6:
                k = self.fresh("k")
                g = self.under((("idx", a, ("b", k), Elem(t[1])), t[1]), (("b", k), I("i64")))
                return (r.choice(["all", "all", "ex"]), k, ("lit", 0), ("len", a), g.bool(d - 1))
            i = self.int(0)
            guard = ("and", ("cmp", "<=", ("lit", 0), i), ("cmp", "<", i, ("len", a)))
            return (r.choice(["and", "imp"]), guard, self.under((("idx", a, i, Elem(t[1])), t[1])).bool(d - 1))
        if arrays and x < 0.79:
            a, t = r.choice(arrays)
            return ("perm", a, r.choice([b for b, u in arrays if u == t]))
        if x < 0.83:
            k = self.fresh("k")
            return (r.choice(["all", "ex"]), k, ("lit", 0), ("lit", r.randint(1, 3)), self.under((("b", k), I("i64"))).bool(d - 1))
        if x < 0.9:
            parts = self.of(lambda t: t[0] in ("struct", "enum", "tuple", "arr", "bool"))
            if parts:
                a, t = r.choice(parts)
                b = self.val(t, d - 1)
                if b is not None:
                    return ("same", a, b)
        return self.call(lambda t: t == BOOL, d) or self.match(d, lambda g: g.bool(d - 1)) or self.bool(d - 1)

    def val(self, t, d):
        """An expression of this type, or None if there is no array to take."""
        r = self.r
        whole = [e for e, _ in self.of(lambda u: u == t)]
        if t == BOOL:
            return self.bool(max(d, 0))
        if t[0] == "int":
            return self.int(d, t[1] if self.code else None)
        if t[0] == "arr" or whole and r.random() < 0.5:
            return r.choice(whole) if whole else None
        if t[0] == "enum":
            i = r.randrange(len(self.w.enums[t[1]]))
            parts = [self.val(u, d - 1) for u in self.w.enums[t[1]][i][1]]
            return None if None in parts else ("variant", t[1], i, tuple(parts))
        parts = [self.val(u, d - 1) for _, u in fields(t, self.w)]
        if None in parts:
            return None
        return ("struct", t[1], tuple(parts)) if t[0] == "struct" else ("tuple", tuple(parts))


# Small changes

def has(e, kinds):
    return isinstance(e, tuple) and (bool(e) and e[0] in kinds or any(has(x, kinds) for x in e))


def nodes(e, path=()):
    """Paths to all expressions in `e`. A tuple whose first item is a word is one."""
    if isinstance(e, tuple):
        if e and isinstance(e[0], str) and e[0] in KINDS:
            yield path, e
        # A divisor has to stay a literal above zero.
        for i, x in enumerate(e[:3] if e[:1] == ("bin",) and e[1] in "/%" else e):
            yield from nodes(x, path + (i,))


KINDS = {"lit", "in", "final", "result", "b", "const", "cmp", "same", "not", "and", "or", "imp", "bin", "ite", "field", "len", "idx", "all", "ex", "perm", "call", "match", "struct", "tuple", "variant"}


def put(e, path, new):
    return new if not path else e[: path[0]] + (put(e[path[0]], path[1:], new),) + e[path[0] + 1 :]


def other(e, r, w, roots, boolean=False):
    """`e` with a small change that may mean something else, of the same type, or None if this place has none."""
    k = e[0]
    if k == "lit":
        return ("lit", not e[1]) if isinstance(e[1], bool) else ("lit", e[1] + r.choice([-1, 1]))
    if k == "cmp":
        return ("cmp", r.choice([o for o in CMP if o != e[1]]), e[2], e[3])
    if k == "bin" and e[1] in "+-":
        return ("bin", "-" if e[1] == "+" else "+", *e[2:])
    if k == "and":
        return r.choice([("or", *e[1:]), e[1], e[2] if not has(e[2], {"idx"}) else e[1]])
    if k == "or":
        return r.choice([("and", *e[1:]), e[1]])
    if k == "imp":
        return r.choice([("imp", e[1], ("not", e[2])), ("and", *e[1:]), ("or", ("not", e[1]), e[2])])
    if k == "ite":
        return r.choice([("ite", e[1], e[3], e[2]), e[2], e[3]])
    if k == "all":
        return r.choice([("ex", *e[1:]), ("all", e[1], ("bin", "+", e[2], ("lit", 1), None), *e[3:]), ("all", e[1], e[2], ("bin", "-", e[3], ("lit", 1), None), e[4])])
    if k == "ex":
        return ("all", *e[1:])
    if k == "match":
        arms = list(e[3])
        same = [(i, j) for i in range(len(arms)) for j in range(i) if len(arms[i][1]) == len(arms[j][1]) == 0]
        if same:
            i, j = r.choice(same)
            arms[i], arms[j] = (*arms[i][:2], arms[j][2]), (*arms[j][:2], arms[i][2])
            return (*e[:3], tuple(arms))
    if k in ("in", "final", "result"):
        t = dict(roots)[e]
        swap = [x for x, u in roots if u == t and x != e]
        return r.choice(swap) if swap else None
    if k == "call":
        params, ret, _ = w.specs[e[1]]
        like = [n for n, (p, q, _) in w.specs.items() if n != e[1] and q == ret and [t for _, t in p] == [t for _, t in params]]
        return ("call", r.choice(like), e[2]) if like else None
    if k == "perm":
        return ("same", *e[1:])
    return None


def equal(e, r, w):
    """`e` in other words, or None."""
    k = e[0]
    flip = {"<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==", "!=": "!="}
    negated = {"<": ">=", "<=": ">", ">": "<=", ">=": "<", "==": "!=", "!=": "=="}
    if k == "cmp":
        return r.choice([("cmp", flip[e[1]], e[3], e[2]), ("not", ("cmp", negated[e[1]], e[2], e[3]))])
    if k == "same":
        return ("same", e[2], e[1])
    if k in ("and", "or") and not has(e, {"idx", "call"}):
        return r.choice([(k, e[2], e[1]), ("not", ("or" if k == "and" else "and", ("not", e[1]), ("not", e[2])))])
    if k == "imp":
        return ("or", ("not", e[1]), e[2])
    if k == "ex":
        return ("not", ("all", *e[1:4], ("not", e[4])))
    if k == "ite":
        return ("ite", ("not", e[1]), e[3], e[2])
    if k == "const":
        return ("lit", w.consts[e[1]][1])
    if k == "bin" and e[1] == "+":
        return ("bin", "+", e[3], e[2], *e[4:])
    if k == "perm":
        return ("perm", e[2], e[1])
    return None


def change(e, r, how):
    """`how` at a random place where it changes something."""
    places = list(nodes(e))
    r.shuffle(places)
    for path, x in places:
        new = how(x)
        if new is not None and new != x:
            return put(e, path, new)
    return e
