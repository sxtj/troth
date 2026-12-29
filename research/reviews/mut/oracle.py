#!/usr/bin/env python3
"""A second opinion on `&mut`: random programs, run here, by `troth run` and by `trothck run`, and proved or refuted.

    python3 tools/limit.py --seconds 180 4 python3 research/reviews/mut/oracle.py run FIRST LAST
    python3 tools/limit.py --seconds 180 4 python3 research/reviews/mut/oracle.py prove FIRST LAST
    python3 research/reviews/mut/oracle.py show SEED | show-proof SEED

Made from research/reviews/enums/oracle.py of the review of enums. The meaning was written from LANGUAGE_SPEC.md and, for
what `trothck` prints, from SOURCE.md. It works on the syntax that the generator makes, with names, so it shares nothing with
the compiler. Names repeat on purpose. The third part of a parameter is `False`, `True` for `mut`, or "ref" for `&mut`.

`run` compares results, final values, faults, and the values of `requires` and `ensures`. `prove` runs a function on
constants and writes down every call that this makes. Each function gets the contract that these calls have: what the
arguments were, the result and the final values. So every contract is true, and `troth prove` should accept many of
these programs. Then one number in one contract, or in a `prove` about the variables of the first function, is
changed. That claim is false for a call that happens, so the program must not be accepted. Exit code 1 if anything disagrees.
"""
import functools, os, random, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
ROOT = os.environ.get("TROTH_ROOT", ROOT)
TROTH = os.environ.get("TROTH", f"{ROOT}/target/release/troth")
TROTHCK = os.environ.get("TROTHCK", f"{ROOT}/formal/.lake/build/bin/trothck")
MAXLEN = 2**63 - 1

# Types: ("int", name, lo, hi), ("bool",), ("arr", t), ("struct", i), ("enum", i), ("tup", (t..))
INTS = [("int", n, lo, hi) for n, lo, hi in
        [(f"i{b}", -(2 ** (b - 1)), 2 ** (b - 1) - 1) for b in (8, 16, 32, 64)] + [(f"u{b}", 0, 2**b - 1) for b in (8, 16, 32, 64)]]
I64, U64, U8, BOOL = INTS[3], INTS[7], INTS[4], ("bool",)


class Fault(Exception):
    pass


class Return(Exception):
    pass


class Stuck(Exception):
    """An array is needed in a specification, and there is none."""


class TooLong(Exception):
    pass


def fit(t, n):
    if not t[2] <= n <= t[3]:
        raise Fault("overflow")
    return n


def quo(a, b):
    return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)


class Gen:
    def __init__(self, seed, proof=False):
        self.r = random.Random(seed)
        self.proof = proof
        self.enums, self.structs, self.specs, self.fns = [], [], [], []
        self.n = 0
        r = self.r
        for _ in range(r.randint(1, 3)):
            if r.random() < 0.4:
                t = [self.ty(1) for _ in range(r.randint(1, 4))]
                if r.random() < 0.6:
                    t = [t[0]] * len(t)
                self.structs.append(t)
            else:
                variants = []
                for _ in range(r.choice([1, 2, 2, 3, 3, 4, 5, 6, 7])):
                    t = [self.ty(1) for _ in range(r.choice([0, 0, 1, 1, 2, 3, 4, 5]))]
                    if t and r.random() < 0.6:
                        t = [t[0]] * len(t)
                    variants.append(t)
                self.enums.append(variants)
        if not self.enums:
            self.enums.append([[], [I64, I64, I64], [BOOL]])
        self.parts_ok = all(self.size(("enum", i)) < 60 for i in range(len(self.enums)))
        for i in range(r.randint(0, 2)):
            self.spec_fn(i)

    def size(self, t):
        if t[0] == "struct":
            return 1 + sum(map(self.size, self.structs[t[1]]))
        if t[0] == "enum":
            return 1 + sum(1 + sum(map(self.size, v)) for v in self.enums[t[1]])
        return 1 + sum(map(self.size, t[1])) if t[0] == "tup" else 1

    def ty(self, d):
        r = self.r
        k = r.random()
        if d and k < 0.2 and self.enums:
            return ("enum", r.randrange(len(self.enums)))
        if d and k < 0.3 and self.structs:
            return ("struct", r.randrange(len(self.structs)))
        if d and k < 0.37:
            return ("tup", tuple(self.ty(d - 1) for _ in range(r.randint(2, 3))))
        if k < 0.47:
            return ("arr", r.choice([I64, I64, BOOL, U8]))
        return r.choice([I64, I64, I64, U64, U8, INTS[0], r.choice(INTS), BOOL])

    def show_ty(self, t):
        return {"int": lambda: t[1], "bool": lambda: "bool", "arr": lambda: f"[{self.show_ty(t[1])}]",
                "struct": lambda: f"S{t[1]}", "enum": lambda: f"E{t[1]}",
                "tup": lambda: f"({', '.join(map(self.show_ty, t[1]))})"}[t[0]]()

    def fields(self, t):
        if t[0] == "struct":
            return [(f"m{i}", x) for i, x in enumerate(self.structs[t[1]])]
        return [(str(i), x) for i, x in enumerate(t[1])] if t[0] == "tup" else []

    # Values

    def value(self, t):
        r = self.r
        if t[0] == "int":
            n = r.choice([0, 1, 1, 2, 2, 3, 4, 5, 7, -1, -2, t[2], t[3], t[3] - 1])
            return n if t[2] <= n <= t[3] else 3
        if t[0] == "bool":
            return r.random() < 0.5
        if t[0] == "arr":
            return ("arr", tuple(self.value(t[1]) for _ in range(r.randint(0, 3))))
        if t[0] == "enum":
            i = r.randrange(len(self.enums[t[1]]))
            return ("var", t[1], i, tuple(map(self.value, self.enums[t[1]][i])))
        return ("tup", tuple(self.value(x) for _, x in self.fields(t)))

    def leaves(self, t, v):
        """The encoding of SOURCE.md. `None` is a side that isn't there."""
        if t[0] == "int" or t[0] == "bool":
            return [str(int(v or 0))]
        if t[0] == "arr":
            return ["(" + " ".join(["arr", *(str(int(x)) for x in (v[1] if v else ()))]) + ")"]
        if t[0] == "enum":
            return self.sum(t[1], range(len(self.enums[t[1]])), v)
        return [l for i, (_, x) in enumerate(self.fields(t)) for l in self.leaves(x, v and v[1][i])]

    def sum(self, e, some, v):
        if len(some) == 1:
            return [l for i, x in enumerate(self.enums[e][some[0]]) for l in self.leaves(x, v and v[3][i])]
        half = len(some) // 2
        right = v is not None and v[2] in some[half:]
        return [str(int(right))] + self.sum(e, some[:half], None if right else v) + self.sum(e, some[half:], v if right else None)

    def show_value(self, t, v):
        """As `troth run` prints it."""
        if t[0] == "int":
            return str(v)
        if t[0] == "bool":
            return "true" if v else "false"
        if t[0] == "arr":
            return "[" + ", ".join(self.show_value(t[1], x) for x in v[1]) + "]"
        if t[0] == "enum":
            vs = [self.show_value(x, y) for x, y in zip(self.enums[t[1]][v[2]], v[3])]
            return f"E{t[1]}::V{v[2]}" + (f"({', '.join(vs)})" if vs else "")
        return "(" + ", ".join(self.show_value(x, y) for (_, x), y in zip(self.fields(t), v[1])) + ")"

    def const(self, t, v):
        """An expression for a value."""
        if t[0] == "arr":
            if not v[1]:
                return ("fill", t, ("bool", True) if t[1] == BOOL else ("lit", t[1], 0), ("lit", I64, 0))
            return ("array", t, [self.const(t[1], x) for x in v[1]])
        if t[0] == "enum":
            return ("new", t[1], v[2], [self.const(x, y) for x, y in zip(self.enums[t[1]][v[2]], v[3])])
        if t[0] == "struct":
            return ("struct", t[1], [(i, self.const(x, v[1][i])) for i, (_, x) in enumerate(self.fields(t))])
        if t[0] == "tup":
            return ("tuple", [self.const(x, y) for x, y in zip(t[1], v[1])])
        return ("bool", v) if t == BOOL else ("lit", t, v)

    # Code. `env` has (name, type, mutable), the innermost last.

    def paths(self, env, spec=False):
        out, seen = [], set()
        for node, t, mutable in reversed(env):
            if node in seen:
                continue
            seen.add(node)
            todo = [(("name", node) if isinstance(node, str) else node, t, mutable)]
            while todo:
                e, t, m = todo.pop()
                out.append((e, t, m))
                todo += [(("field", e, l, i), x, m and t[0] == "struct") for i, (l, x) in enumerate(self.fields(t))]
        return out

    def path(self, env, ok):
        found = [p for p in self.paths(env) if ok(p)]
        return self.r.choice(found) if found else None

    def expr(self, t, env, d, calls=True):
        r = self.r
        k = r.random()
        if d > -1 and calls and self.fns and r.random() < 0.2:
            c = self.call_like(t, env, d, calls)
            if c:
                return c
        if d <= 0 or k < 0.3:
            p = r.random() < 0.85 and self.path(env, lambda p: p[1] == t)
            if p:
                return p[0]
            if d <= -2:
                return self.const(t, self.value(t))
            return self.make(t, env, d - 1, calls)
        if k < 0.38:
            return ("if", self.expr(BOOL, env, d - 1, calls), self.block(t, env, d - 1, calls), self.block(t, env, d - 1, calls))
        if k < 0.58:
            return self.match(t, env, d - 1, calls)
        if k < 0.7:
            ts = (t, self.ty(0)) if r.random() < 0.5 else (self.ty(0), t)
            return ("field", ("tuple", [self.expr(x, env, d - 1, calls) for x in ts]), str(ts.index(t)), ts.index(t))
        if k < 0.76 and t[0] in ("int", "bool"):
            p = self.path(env, lambda p: p[1] == ("arr", t))
            if p:
                return ("index", p[0], self.expr(r.choice([U64, I64]), env, 0, calls))
        return self.make(t, env, d, calls)

    def call_like(self, t, env, d, calls):
        fs = [i for i, f in enumerate(self.fns) if f["ret"] == t]
        i = fs and self.r.choice(fs)
        return self.call_to(i, self.fns[i]["params"], env, d, calls) if fs else None

    def call_to(self, i, params, env, d, calls):
        """`None` if there is no place for a `&mut` parameter."""
        r, args, taken = self.r, [None] * len(params), []
        for j, (_, t, m) in enumerate(params):
            if m == "ref":
                p = self.path(env, lambda p: p[2] and p[1] == t and all(apart(p[0], q) for q in taken))
                if not p:
                    return None
                taken.append(p[0])
                args[j] = ("ref", p[0])
        for j, (_, t, m) in enumerate(params):
            if m != "ref":
                # Often what the call changes, before or after another call changes it.
                same = [p for p in self.paths(env) if p[1] == t and not all(apart(p[0], q) for q in taken)]
                args[j] = r.choice(same)[0] if same and r.random() < 0.4 else self.expr(t, env, d - 1, calls)
        return ("call", i, args)

    def call_stmt(self, env, d, calls):
        """A call, after variables for the `&mut` parameters that have no place."""
        r, out = self.r, []
        i = r.randrange(len(self.fns))
        for _, t, m in self.fns[i]["params"]:
            if m == "ref" and (r.random() < 0.2 or not self.path(env, lambda p: p[2] and p[1] == t)):
                around = [("struct", s) for s, ts in enumerate(self.structs) if t in ts]
                t = r.choice(around) if around and r.random() < 0.5 else t
                name = self.new_name(env)
                out.append(("let", [(True, name)], t, self.expr(t, env, d - 1, calls)))
                env = env + [(name, t, True)]
        c = self.call_to(i, self.fns[i]["params"], env, d, calls)
        return out + ([("drop", c)] if c else []), env

    def make(self, t, env, d, calls):
        r = self.r
        sub = lambda t: self.expr(t, env, d - 1, calls)
        if t[0] == "enum":
            i = r.randrange(len(self.enums[t[1]]))
            return ("new", t[1], i, [sub(x) for x in self.enums[t[1]][i]])
        if t[0] == "struct":
            order = list(enumerate(self.structs[t[1]]))
            r.shuffle(order)
            return ("struct", t[1], [(i, sub(x)) for i, x in order])
        if t[0] == "tup":
            return ("tuple", [sub(x) for x in t[1]])
        if t[0] == "arr":
            if r.random() < 0.4:
                return ("fill", t, sub(t[1]), ("lit", I64, r.choice([0, 1, 2, 3, 3, -1])))
            return ("array", t, [sub(t[1]) for _ in range(r.randint(1, 3))])
        if t == BOOL:
            k = r.random()
            if k < 0.15 or d <= 0:
                return ("bool", r.random() < 0.5)
            if k < 0.25:
                return ("not", sub(BOOL))
            if k < 0.45:
                return (r.choice(["&&", "||"]), sub(BOOL), self.expr(BOOL, env, d - 1, False))
            x = r.choice([I64, U8, r.choice(INTS)])
            return ("cmp", r.choice(["==", "!=", "<", "<=", ">", ">="]), sub(x), sub(x))
        k = r.random()
        if k < 0.35 or d <= 0:
            return ("lit", t, self.value(t))
        if t == U64 and k < 0.5:
            p = self.path(env, lambda p: p[1][0] == "arr")
            if p:
                return ("len", p[0])
        if k < 0.6:
            return ("as", t, sub(r.choice(INTS)))
        return ("bin", t, r.choice("++--*/%"), sub(t), sub(t))

    def new_name(self, env, avoid=()):
        names = [n for n in "xyzwe" if n not in self.fixed and n not in avoid]
        return self.r.choice(names) if names and self.r.random() < 0.85 else self.fresh()

    def fresh(self):
        self.n += 1
        return f"n{self.n}"

    def arms(self, e, body, name, mut=True):
        """Arms in any order. `body` gets the variables. `name` makes one from those that are taken."""
        r = self.r
        left = list(range(len(self.enums[e])))
        r.shuffle(left)
        out = []
        while left:
            if r.random() < 0.22 and out or r.random() < 0.05:
                out.append((None, [], body([])))
                break
            i = left.pop()
            names, new = [], []
            for x in self.enums[e][i]:
                if r.random() < 0.15:
                    names.append((False, "_"))
                    continue
                n, m = name([n for _, n in names]), mut and r.random() < 0.35
                names.append((m, n))
                new.append((n, x, m))
            out.append((i, names, body(new)))
        return out

    def match(self, t, env, d, calls):
        """`t` is None for a statement."""
        r = self.r
        e = r.randrange(len(self.enums))
        of = self.expr(("enum", e), env, d, calls)
        some = [False]

        def body(new):
            if t and r.random() < 0.5:
                some[0] = True
                return ("value", self.expr(t, env + new, d, calls))
            if r.random() < 0.12 and self.may_return and (some[0] or not t):
                out, inner = self.stmts(env + new, d, 1, calls)
                return ("block", out + [("return", self.expr(self.ret, inner, d - 1, calls))], None)
            some[0] = True
            return self.block(t, env + new, d, calls)

        return ("match", of, e, self.arms(e, body, lambda taken: self.new_name(env, taken)))

    def block(self, t, env, d, calls):
        out, env = self.stmts(env, d, self.r.choice([0, 0, 1, 2]), calls) if t else self.stmts(env, d, 2, calls)
        return ("block", out, t and self.expr(t, env, d, calls))

    def stmts(self, env, d, n, calls):
        out = []
        for _ in range(n):
            if calls and self.fns and self.r.random() < 0.25:
                some, env = self.call_stmt(env, d, calls)
                out += some
                continue
            s, env = self.stmt(env, d, calls)
            out.append(s)
        return out, env

    def stmt(self, env, d, calls):
        r = self.r
        k = r.random()
        if k < 0.1 and self.claims:
            c = self.claims.pop()
            return ("prove", c, self.formula(self.spec_env(env), 3)), env
        if k < 0.35:
            t = ("enum", r.randrange(len(self.enums))) if r.random() < 0.4 else self.ty(1)
            name = self.new_name(env)
            m = r.random() < 0.7
            return ("let", [(m, name)], t if r.random() < 0.7 else None, self.expr(t, env, d, calls)), env + [(name, t, m)]
        if k < 0.42:
            ts = tuple(self.ty(1) for _ in range(r.randint(2, 4)))
            names = []
            for _ in ts:
                names.append((r.random() < 0.5, self.new_name(env, [n for _, n in names])))
            e = ("tuple", [self.expr(t, env, d - 1, calls) for t in ts])
            return ("let", names, None, e), env + [(n, t, m) for (m, n), t in zip(names, ts)]
        if k < 0.65:
            p = self.path(env, lambda p: p[2])
            if p:
                e, t, _ = p
                if t[0] == "arr" and r.random() < 0.7:
                    return ("store", e, self.expr(r.choice([I64, U64]), env, 0, calls), self.expr(t[1], env, d - 1, calls)), env
                c = calls and self.fns and r.random() < 0.3 and self.call_like(t, env, d, calls)
                return ("assign", e, c or self.expr(t, env, d, calls)), env
        if d <= 0:
            return ("drop", self.expr(I64, env, 0, calls)), env
        if k < 0.72:
            other = self.block(None, env, d - 1, calls) if r.random() < 0.6 else None
            return ("ifs", self.expr(BOOL, env, d - 1, calls), self.block(None, env, d - 1, calls), other), env
        if k < 0.9:
            return ("matchs", self.match(None, env, d - 1, calls)), env
        if k < 0.94 and not self.proof:
            i = "i" + self.fresh()
            inner = env + [(i, I64, False)]
            inv = self.formula(self.spec_env(inner), 2)
            return ("loop", i, r.randint(1, 3), inv, self.block(None, inner, d - 1, calls)), env
        if k < 0.96 and self.may_return:
            return ("ifs", self.expr(BOOL, env, d - 1, calls), ("block", [("return", self.expr(self.ret, env, d - 1, calls))], None), None), env
        if k < 0.98 and not self.proof:
            return ("assert", self.expr(BOOL, env, d - 1, calls)), env
        return ("drop", self.expr(self.ty(1), env, d - 1, calls)), env

    # Specifications. In `env` a name can also be a node, as ("old", x) and ("result",).

    def spec_env(self, env):
        return [("result" if n == "result" else n, t, m) for n, t, m in env] + [
            # Not if a local variable hides the parameter.
            (("old", n), t, False) for n, t, m in self.params if m and sum(x[0] == n for x in env) == 1]

    def visible(self, env):
        return {n if isinstance(n, str) else n[-1] for n, _, _ in env}

    def spec_name(self, env, taken=()):
        free = [n for n in "xyzwuvt" if n not in self.visible(env) and n not in taken]
        return self.r.choice(free) if free else self.fresh()

    def spec_match(self, env, body):
        r = self.r
        found = [p for p in self.paths(env) if p[1][0] == "enum"]
        if found and r.random() < 0.9:
            of, (_, e), _ = r.choice(found)
        else:
            e = r.randrange(len(self.enums))
            of = self.spec(("enum", e), env, 1)
        return ("match", of, e, self.arms(e, lambda new: ("value", body(env + new)), lambda taken: self.spec_name(env, taken), False))

    def spec(self, t, env, d):
        """A value of any type."""
        r = self.r
        if t[0] == "int":
            return self.term(env, d)
        if t == BOOL:
            return self.formula(env, d)
        p = r.random() < (0.9 if t[0] == "arr" else 0.6) and self.path(env, lambda p: p[1] == t)
        if p:
            return p[0]
        if d > 0 and t[0] != "arr":
            k = r.random()
            if k < 0.2:
                return self.spec_match(env, lambda env: self.spec(t, env, d - 1))
            if k < 0.3:
                return ("if", self.formula(env, d - 1), *(("value", self.spec(t, env, d - 1)) for _ in "ab"))
        if t[0] == "arr":
            raise Stuck
        if t[0] == "enum":
            some = [i for i, v in enumerate(self.enums[t[1]]) if self.makeable(v, env)]
            if not some:
                raise Stuck
            i = r.choice(some)
            return ("new", t[1], i, [self.spec(x, env, d - 1) for x in self.enums[t[1]][i]])
        if t[0] == "struct":
            order = list(enumerate(self.structs[t[1]]))
            r.shuffle(order)
            return ("struct", t[1], [(i, self.spec(x, env, d - 1)) for i, x in order])
        return ("tuple", [self.spec(x, env, d - 1) for x in t[1]])

    def makeable(self, ts, env):
        return all(t[0] in ("int", "bool") for t in ts) or self.r.random() < 0.3

    def term(self, env, d):
        try:
            return self.try_term(env, d)
        except Stuck:
            return ("lit", I64, 1)

    def formula(self, env, d):
        try:
            return self.try_formula(env, d)
        except Stuck:
            return ("bool", True)

    def try_term(self, env, d):
        r = self.r
        k = r.random()
        if d <= 0 or k < 0.35:
            p = r.random() < 0.8 and self.path(env, lambda p: p[1][0] == "int")
            return p[0] if p else ("lit", I64, r.choice([0, 1, 2, 3, 4, 5, 7, -1, -2]))
        if k < 0.6:
            return self.spec_match(env, lambda env: self.term(env, d - 1))
        if k < 0.65:
            return ("if", self.formula(env, d - 1), *(("value", self.term(env, d - 1)) for _ in "ab"))
        if k < 0.75:
            p = self.path(env, lambda p: p[1][0] == "arr")
            if p:
                return ("len", p[0]) if p[1][1] == BOOL or r.random() < 0.4 else ("index", p[0], self.term(env, d - 1))
        if k < 0.85:
            return self.spec_call(env, d, lambda t: t[0] == "int") or ("lit", I64, 1)
        if k < 0.9:
            return ("bin", None, r.choice("*/%"), self.term(env, d - 1), ("lit", I64, r.randint(1, 4)))
        return ("bin", None, r.choice("+-"), self.term(env, d - 1), self.term(env, d - 1))

    def try_formula(self, env, d):
        r = self.r
        k = r.random()
        if d <= 0:
            p = r.random() < 0.4 and self.path(env, lambda p: p[1] == BOOL)
            return p[0] if p else ("cmp", r.choice(["==", "!=", "<", "<=", ">", ">="]), self.term(env, 0), self.term(env, 0))
        if k < 0.25:
            return self.spec_match(env, lambda env: self.formula(env, d - 1))
        if k < 0.42:
            p = self.path(env, lambda p: p[1][0] != "int")
            e = p and self.spec(p[1], env, d - 1)
            if e:
                return ("cmp", r.choice(["==", "!="]), *r.sample([p[0], e], 2))
        if k < 0.47:
            p = self.path(env, lambda p: p[1][0] == "arr")
            q = p and self.path(env, lambda q: q[1] == p[1])
            if p:
                return ("perm", p[0], q[0])
        if k < 0.62:
            return (r.choice(["&&", "||", "==>"]), self.formula(env, d - 1), self.formula(env, d - 1))
        if k < 0.67:
            return ("not", self.formula(env, d - 1))
        if k < 0.72:
            return ("if", self.formula(env, d - 1), *(("value", self.formula(env, d - 1)) for _ in "ab"))
        if k < 0.8:
            p = self.path(env, lambda p: p[1][0] == "arr")
            v = self.spec_name(env)
            hi = ("len", p[0]) if p else ("lit", I64, 3)
            return (r.choice(["forall", "exists"]), v, ("lit", I64, 0), hi, self.formula(env + [(v, I64, False)], d - 1))
        if k < 0.88:
            e = self.spec_call(env, d, lambda t: t == BOOL)
            if e:
                return e
        return ("cmp", r.choice(["==", "!=", "<", "<=", ">", ">="]), self.term(env, d - 1), self.term(env, d - 1))

    def spec_call(self, env, d, ok):
        fs = [i for i, f in enumerate(self.specs) if ok(f["ret"])]
        if not fs:
            return None
        i = self.r.choice(fs)
        args = [self.spec(t, env, d - 1) for _, t, _ in self.specs[i]["params"]]
        return ("scall", i, args)

    def spec_fn(self, i):
        r = self.r
        names = r.sample("abcxy", r.randint(1, 4))
        params = [(n, ("enum", r.randrange(len(self.enums))) if j == 0 else self.ty(1), False) for j, n in enumerate(names)]
        self.params = []
        ret = r.choice([I64, BOOL])
        body = self.spec(ret, params, 2)
        self.specs.append({"params": params, "ret": ret, "body": body})

    # Functions

    def function(self, simple=False):
        r = self.r
        names = r.sample("pqxyze", r.randint(1, 4 if self.proof else 5))
        params = []
        for n in names:
            m = r.choice(["ref", "ref", True, False, False])
            t = self.ty(2)
            if simple or m == "ref" and r.random() < 0.6:
                t = r.choice([I64, I64, I64, U8, BOOL, ("arr", I64)])
            params.append((n, t, m))
        self.params = params
        changed = [t for _, t, m in params if m == "ref"]
        self.ret = r.choice(changed) if changed and r.random() < 0.5 else self.ty(2)
        self.may_return = True
        self.claims = []
        contract = self.proof or r.random() < 0.7
        # With `ensures`, nothing in the code may have the name of a parameter.
        self.fixed = set(names) if contract else set()
        req = self.formula(params, 2)
        after = [(("old", n) if m else n, t, False) for n, t, m in params] + [(("result",), self.ret, False)]
        after += [(("final", n), t, False) for n, t, m in params if m == "ref"]
        ens = self.formula(after, 3) if contract else None
        start, d = [], 1 if self.proof else 2
        down = next((n for n, t, m in params if t[0] == "int" and m != "ref"), None)
        if down and r.random() < 0.3:
            # Recursion, which may swap its `&mut` parameters.
            args = []
            for n, t, m in params:
                left = [q for q, u, k in params if k == "ref" and u == t and ("ref", ("name", q)) not in args]
                args.append(("ref", ("name", r.choice(left))) if m == "ref" else ("name", n))
            t = next(t for n, t, _ in params if n == down)
            args[names.index(down)] = ("bin", t, "-", ("name", down), ("lit", I64, 1))
            test = ("&&", ("cmp", ">", ("name", down), ("lit", I64, 0)), ("cmp", "<", ("name", down), ("lit", I64, 4)))
            start.append(("ifs", test, ("block", [("drop", ("call", len(self.fns), args))], None), None))
        env = params
        if self.proof and self.fns:
            first, env = self.call_stmt(env, d, True)
            start += first
        body, env = self.stmts(env, d, r.randint(0, 2) if self.proof else r.randint(1, 4), True)
        f = {"params": params, "ret": self.ret, "req": req, "ens": ens, "body": ("block", start + body, self.expr(self.ret, env, d))}
        self.fns.append(f)
        return f

    def program(self):
        for i in range(self.r.randint(1, 3)):
            self.function(simple=i == 0)
        self.function(simple=True)
        return self

    def proof_program(self):
        """`contracts` replaces the contracts. The last function has a `snap` for a `prove` about its variables."""
        for i in range(self.r.randint(2, 3)):
            self.function(simple=self.r.random() < 0.7)
        block = self.fns[-1]["body"]
        ts = {n: (t, m) for n, t, m in self.params}
        self.snap = ["snap", ts, None]
        block[1].append(self.snap)
        return self

    # Text

    def text(self):
        out = [f"struct S{i} {{ {', '.join(f'm{j}: {self.show_ty(t)}' for j, t in enumerate(s))} }}" for i, s in enumerate(self.structs)]
        for i, e in enumerate(self.enums):
            vs = [f"V{j}" + (f"({', '.join(map(self.show_ty, v))})" if v else "") for j, v in enumerate(e)]
            out.append(f"enum E{i} {{ {', '.join(vs)} }}")
        for i, f in enumerate(self.specs):
            out.append(f"spec fn s{i}({self.show_params(f)}) -> {self.show_ty(f['ret'])} {{ {self.show(f['body'], True)} }}")
        for i, f in enumerate(self.fns):
            req = f" requires {{ {self.show(f['req'], True)} }}" if f["req"] else ""
            ens = f" ensures {{ {self.show(f['ens'], True)} }}" if f["ens"] else ""
            out.append(f"fn f{i}({self.show_params(f)}) -> {self.show_ty(f['ret'])}{req}{ens}\n{self.show(f['body'])}")
        return "\n".join(out) + "\n"

    def show_params(self, f):
        return ", ".join(f"{'mut ' if m is True else ''}{n}: {'&mut ' if m == 'ref' else ''}{self.show_ty(t)}" for n, t, m in f["params"])

    def show(self, e, spec=False):
        s = lambda e: self.show(e, spec)
        k = e[0]
        if k == "lit":
            if spec or e[1] == I64:
                return str(e[2])
            # A literal under `as` is an `i64`.
            half = e[2] // 2
            return f"({e[2]} as {e[1][1]})" if e[2] < 2**63 else f"(({half} as u64) * 2 + {e[2] % 2})"
        if k == "bool":
            return "true" if e[1] else "false"
        if k == "name":
            return e[1]
        if k in ("old", "final"):
            return f"{k}({e[1]})"
        if k == "ref":
            return f"&mut {s(e[1])}"
        if k == "result":
            return "result"
        if k == "field":
            return f"{s(e[1])}.{e[2]}"
        if k == "len":
            return f"{s(e[1])}.len()"
        if k == "index":
            return f"{s(e[1])}[{s(e[2])}]"
        if k == "not":
            return f"!({s(e[1])})"
        if k in ("&&", "||", "==>"):
            return f"({s(e[1])} {k} {s(e[2])})"
        if k == "cmp":
            return f"({s(e[2])} {e[1]} {s(e[3])})"
        if k == "bin":
            return f"({s(e[3])} {e[2]} {s(e[4])})"
        if k == "as":
            return f"({s(e[2])} as {e[1][1]})"
        if k == "perm":
            return f"permutation({s(e[1])}, {s(e[2])})"
        if k in ("forall", "exists"):
            return f"({k} {e[1]} in {s(e[2])}..{s(e[3])}: {s(e[4])})"
        if k == "new":
            return f"E{e[1]}::V{e[2]}" + (f"({', '.join(map(s, e[3]))})" if e[3] else "")
        if k == "struct":
            return f"(S{e[1]} {{ {', '.join(f'm{i}: {s(x)}' for i, x in e[2])} }})"
        if k == "tuple":
            return f"({', '.join(map(s, e[1]))})"
        if k == "array":
            return f"[{', '.join(map(s, e[2]))}]"
        if k == "fill":
            return f"[{s(e[2])}; {s(e[3])}]"
        if k == "call" or k == "scall":
            return f"{'fs'[k == 'scall']}{e[1]}({', '.join(map(s, e[2]))})"
        body = lambda b: s(b) if b[0] == "block" else f"{{ {s(b[1])} }}"
        if k == "if":
            return f"(if {s(e[1])} {body(e[2])} else {body(e[3])})"
        if k == "match":
            return f"({self.show_match(e, spec)})"
        assert k == "block", k
        return "{ " + "\n".join(map(self.show_stmt, e[1])) + (f"\n{s(e[2])}" if e[2] else "") + " }"

    def show_match(self, e, spec=False):
        arms = []
        for i, names, b in e[3]:
            ns = ", ".join(("mut " if m else "") + n for m, n in names)
            pattern = "_" if i is None else f"E{e[2]}::V{i}" + (f"({ns})" if names else "")
            arms.append(f"{pattern} => " + (f"{self.show(b[1], spec)}," if b[0] == "value" else self.show(b)))
        return f"match {self.show(e[1], spec)} {{ {' '.join(arms)} }}"

    def show_stmt(self, st):
        s, k = self.show, st[0]
        if k == "let":
            names = ", ".join(("mut " if m else "") + n for m, n in st[1])
            return f"let {names if len(st[1]) == 1 else f'({names})'}{': ' + self.show_ty(st[2]) if st[2] else ''} = {s(st[3])};"
        if k == "store":
            return f"{s(st[1])}[{s(st[2])}] = {s(st[3])};"
        if k == "assign":
            return f"{s(st[1])} = {s(st[2])};"
        if k == "drop":
            return f"{s(st[1])};"
        if k == "ifs":
            return f"if {s(st[1])} {s(st[2])}" + (f" else {s(st[3])}" if st[3] else "")
        if k == "matchs":
            return self.show_match(st[1])
        if k == "loop":
            body = s(st[4])
            return f"let mut {st[1]}: i64 = 0; while {st[1]} < {st[2]} invariant {{ {s(st[3], True)} }} decreases {st[2]} - {st[1]} {{ {st[1]} = {st[1]} + 1; if true {body} }}"
        if k == "prove":
            return f"prove {s(st[2], True)};"
        if k == "snap":
            return "" if st[2] is None or len(st) < 4 else f"prove {s(st[3], True)};"
        return f"{k} {s(st[1])};"

    # Meaning. `env` is a list of [name, value], and a block forgets what it added.

    def run(self, i, args):
        """The result, and the final values of the `&mut` parameters."""
        f = self.fns[i]
        env = [[n, v] for (n, _, _), v in zip(f["params"], args)]
        # These cells are the parameters, whatever hides them later.
        refs = [cell for (_, _, m), cell in zip(f["params"], env) if m == "ref"]
        self.depth += 1
        call = [i, args, None]
        self.log.append(call)
        try:
            v = self.eval(f["body"], env)
        except Return as r:
            v = r.args[0]
        finally:
            self.depth -= 1
        call[2] = (v, [cell[1] for cell in refs])
        return call[2]

    def look(self, env, name):
        return next(c for c in reversed(env) if c[0] == name)

    def eval(self, e, env):
        self.steps = getattr(self, "steps", 0) + 1
        if self.steps > 60000:
            raise TooLong
        k, ev = e[0], lambda x: self.eval(x, env)
        if k == "lit":
            return e[2]
        if k == "bool":
            return e[1]
        if k == "name":
            return self.look(env, e[1])[1]
        if k == "field":
            return ev(e[1])[1][e[3]]
        if k == "len":
            return len(ev(e[1])[1])
        if k == "index":
            a, i = ev(e[1])[1], ev(e[2])
            if not 0 <= i < len(a):
                raise Fault("bounds")
            return a[i]
        if k == "not":
            return not ev(e[1])
        if k == "&&":
            return ev(e[1]) and ev(e[2])
        if k == "||":
            return ev(e[1]) or ev(e[2])
        if k == "cmp":
            a, b = ev(e[2]), ev(e[3])
            return compare(e[1], a, b)
        if k == "bin":
            a, b = ev(e[3]), ev(e[4])
            if e[2] in "/%":
                if b == 0:
                    raise Fault("div-zero")
                q = fit(e[1], quo(a, b))
                return q if e[2] == "/" else a - b * q
            return fit(e[1], a + b if e[2] == "+" else a - b if e[2] == "-" else a * b)
        if k == "as":
            return fit(e[1], ev(e[2]))
        if k == "new":
            return ("var", e[1], e[2], tuple(ev(x) for x in e[3]))
        if k == "struct":
            vs = {i: ev(x) for i, x in e[2]}
            return ("tup", tuple(vs[i] for i in range(len(vs))))
        if k == "tuple":
            return ("tup", tuple(ev(x) for x in e[1]))
        if k == "array":
            return ("arr", tuple(ev(x) for x in e[2]))
        if k == "fill":
            x, n = ev(e[2]), ev(e[3])
            if not 0 <= n <= MAXLEN:
                raise Fault("overflow")
            return ("arr", (x,) * n)
        if k == "call":
            # By value first, from left to right. Then the places are read.
            args = [None if x[0] == "ref" else ev(x) for x in e[2]]
            places = [x[1] for x in e[2] if x[0] == "ref"]
            args = [ev(x[1]) if x[0] == "ref" else a for x, a in zip(e[2], args)]
            if self.depth > 30:
                raise TooLong
            v, finals = self.run(e[1], args)
            for place, final in zip(places, finals):
                self.put(place, None, final, env)
                self.borrows += 1
            return v
        if k == "if":
            return ev(e[2] if ev(e[1]) else e[3])
        if k == "value":
            return ev(e[1])
        if k == "match":
            v = ev(e[1])
            names, body = choose(e, v)
            return self.eval(body, env + bind(names, v))
        assert k == "block", k
        inner = list(env)  # The cells are shared, the list isn't.
        for st in e[1]:
            self.do(st, inner)
        return self.eval(e[2], inner) if e[2] else None

    def put(self, place, i, v, env):
        """`place = v`, or `place[i] = v`."""
        path = []
        while place[0] == "field":
            path.insert(0, place[3])
            place = place[1]
        cell = self.look(env, place[1])

        def put(old, path):
            if path:
                vs = list(old[1])
                vs[path[0]] = put(vs[path[0]], path[1:])
                return (old[0], tuple(vs))
            if i is None:
                return v
            if not 0 <= i < len(old[1]):
                raise Fault("bounds")
            return ("arr", old[1][:i] + (v,) + old[1][i + 1:])

        cell[1] = put(cell[1], path)

    def do(self, st, env):
        k = st[0]
        if k == "let":
            v = self.eval(st[3], env)
            vs = [v] if len(st[1]) == 1 else v[1]
            env += [[n, x] for (_, n), x in zip(st[1], vs)]
        elif k in ("assign", "store"):
            i = self.eval(st[2], env) if k == "store" else None
            v = self.eval(st[-1], env)
            self.put(st[1], i, v, env)
        elif k == "drop" or k == "matchs":
            self.eval(st[1], env)
        elif k == "ifs":
            if self.eval(st[1], env):
                self.eval(st[2], env)
            elif st[3]:
                self.eval(st[3], env)
        elif k == "loop":
            cell = [st[1], 0]
            env.append(cell)
            while cell[1] < st[2]:
                cell[1] += 1
                self.eval(st[4], env)
        elif k == "return":
            raise Return(self.eval(st[1], env))
        elif k == "assert":
            if not self.eval(st[1], env):
                raise Fault("assert")
        else:
            assert k == "snap"
            st[2] = {n: self.look(env, n)[1] for n in st[1]}

    def spec_value(self, e, env, old, result):
        self.steps = getattr(self, "steps", 0) + 1
        if self.steps > 60000:
            raise TooLong
        k, ev = e[0], lambda x: self.spec_value(x, env, old, result)
        if k == "name":
            return self.look(env, e[1])[1]
        if k == "old":
            return old[e[1]]
        if k == "final":
            return old[("final", e[1])]
        if k == "result":
            return result
        if k == "index":
            a, i = ev(e[1])[1], ev(e[2])
            return a[i] if 0 <= i < len(a) else 0
        if k == "==>":
            return not ev(e[1]) or ev(e[2])
        if k == "bin":
            a, b = ev(e[3]), ev(e[4])
            n = {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: quo(a, b), "%": lambda: a - b * quo(a, b)}[e[2]]()
            self.big = max(self.big, abs(n))
            return n
        if k == "perm":
            a, b = ev(e[1])[1], ev(e[2])[1]
            return sorted(a) == sorted(b)
        if k in ("forall", "exists"):
            q = all if k == "forall" else any
            return q(self.spec_value(e[4], env + [[e[1], i]], old, result) for i in range(ev(e[2]), ev(e[3])))
        if k == "scall":
            f = self.specs[e[1]]
            return self.spec_value(f["body"], [[n, ev(x)] for (n, _, _), x in zip(f["params"], e[2])], None, None)
        if k == "match":
            v = ev(e[1])
            names, body = choose(e, v)
            return self.spec_value(body[1], env + bind(names, v), old, result)
        if k == "lit":
            return e[2]
        if k == "bool":
            return e[1]
        if k == "field":
            return ev(e[1])[1][e[3]]
        if k == "len":
            return len(ev(e[1])[1])
        if k == "not":
            return not ev(e[1])
        if k == "&&":
            return ev(e[1]) and ev(e[2])
        if k == "||":
            return ev(e[1]) or ev(e[2])
        if k == "cmp":
            return compare(e[1], ev(e[2]), ev(e[3]))
        if k == "new":
            return ("var", e[1], e[2], tuple(ev(x) for x in e[3]))
        if k == "struct":
            vs = {i: ev(x) for i, x in e[2]}
            return ("tup", tuple(vs[i] for i in range(len(vs))))
        if k == "tuple":
            return ("tup", tuple(ev(x) for x in e[1]))
        if k == "if":
            return ev(e[2] if ev(e[1]) else e[3])
        assert k == "value", k
        return ev(e[1])


def compare(op, a, b):
    return {"==": lambda: a == b, "!=": lambda: a != b, "<": lambda: a < b, "<=": lambda: a <= b, ">": lambda: a > b, ">=": lambda: a >= b}[op]()


def choose(e, v):
    return next((names, body) for i, names, body in e[3] if i is None or i == v[2])


def apart(p, q):
    """Whether neither place is a part of the other."""
    def path(e):
        return path(e[1]) + (e[3],) if e[0] == "field" else (e[1],)
    return any(a != b for a, b in zip(path(p), path(q)))


def bind(names, v):
    return [[n, x] for (_, n), x in zip(names, v[3]) if n != "_"]


def outcome(g, i, args):
    """(result, requires, ensures, how large integers in the contracts were)"""
    g.steps, g.log, g.big, g.depth, g.borrows = 0, [], 0, 0, 0
    f = g.fns[i]
    env = [[n, v] for (n, _, _), v in zip(f["params"], args)]
    req = bool(g.spec_value(f["req"], env, None, None)) if f["req"] else True
    try:
        v, finals = g.run(i, args)
    except Fault as e:
        return ("fault", e.args[0]), req, None, g.big
    old = dict(env) | {("final", n): x for n, x in zip([n for n, _, m in f["params"] if m == "ref"], finals)}
    ens = bool(g.spec_value(f["ens"], env, old, v)) if f["ens"] else True
    return ("done", (v, finals)), req, ens, g.big


def write(text):
    fd, path = tempfile.mkstemp(suffix=".troth")
    with os.fdopen(fd, "w") as f:
        f.write(text)
    return path


def call(*command, input=""):
    return subprocess.run(command, input=input, capture_output=True, text=True, timeout=60)


def check_runs(seed):
    """Counts, and what disagrees."""
    n = {"programs": 1}
    count = lambda what: n.__setitem__(what, n.get(what, 0) + 1)
    g = Gen(seed).program()
    if not g.parts_ok:
        return {"skipped: large types": 1}, []
    text = g.text()
    path = write(text)
    bad = []
    try:
        tree = call(TROTH, "tree", path)
        if tree.returncode:
            line = tree.stderr.splitlines()[0]
            if "too-large" in line or "too-deep" in line:
                return {"skipped: program too large": 1}, []
            if "unreachable-code" in line:
                return {"skipped: every arm of a `match` returns": 1}, []
            return n, [f"seed {seed}: doesn't compile: {tree.stderr[:600]}\n{text}"]
        tree_path = write(tree.stdout)
        cases = []
        for i, f in enumerate(g.fns):
            for _ in range(4):
                args = [g.value(t) for _, t, _ in f["params"]]
                try:
                    cases.append((i, args, outcome(g, i, args)))
                    n["places written back"] = n.get("places written back", 0) + g.borrows
                except TooLong:
                    count("too long")
        # `trothck` takes the arguments by value first.
        lean_args = lambda i, args: sorted(zip(g.fns[i]["params"], args), key=lambda x: x[0][2] == "ref")
        lines = [f"(run {i} 200000 ({' '.join(l for (_, t, _), a in lean_args(i, args) for l in g.leaves(t, a))}))" for i, args, _ in cases]
        lean = call(TROTHCK, "run", tree_path, input="\n".join(lines) + "\n")
        os.unlink(tree_path)
        if lean.returncode:
            return n, [f"seed {seed}: trothck: {lean.stderr[:300]}\n{text}"]
        for (i, args, ((kind, v), req, ens, big)), answer in zip(cases, lean.stdout.splitlines()):
            f = g.fns[i]
            refs = [(n, t) for n, t, m in f["params"] if m == "ref"]
            shown = [g.show_value(t, a) for (_, t, _), a in zip(f["params"], args)]
            b = lambda x: "true" if x else "false"
            if kind == "done":
                v, finals = v
                leaves = g.leaves(f["ret"], v) + [l for (_, t), x in zip(refs, finals) for l in g.leaves(t, x)]
                want = f"(done ({' '.join(leaves)}) (req {b(req)}) (ens {b(ens)}))"
            else:
                want = f"(fault {v} (req {b(req)}))"
            count(f"trothck {kind}")
            count(f"requires {req}, ensures {ens}")
            if answer.startswith("(fuel") or answer == "(limit)":
                count("trothck gave up")
            elif answer != want:
                bad.append(f"seed {seed}: f{i}({shown}): trothck {answer}, here {want}\n{text}")
            if all(t[0] in ("int", "bool", "arr") for _, t, _ in f["params"]):
                r = call(TROTH, "run", path, f"f{i}", *[s.replace(" ", "") for s in shown])
                got = r.stdout.strip() if r.returncode == 0 else r.stderr.strip().splitlines()[-1].split("fault: ")[-1]
                want = v
                if kind == "done":
                    want = "\n".join([g.show_value(f["ret"], v)] + [f"final({n}) = {g.show_value(t, x)}" for (n, t), x in zip(refs, finals)])
                count(f"troth {kind}")
                if got != want:
                    bad.append(f"seed {seed}: f{i}({shown}): troth {got}, here {want}\n{text}")
                note = "requires" if "don't satisfy `requires`" in r.stderr else "ensures" if "`ensures` doesn't hold" in r.stderr else None
                mine = "requires" if not req else "ensures" if ens is False else None
                if note != mine and big < 2**120:
                    bad.append(f"seed {seed}: f{i}({shown}): troth says {note}, here {mine}\n{text}")
    finally:
        os.unlink(path)
    return n, bad


def contracts(g, log, wrong=None):
    """Gives every function the contract of its calls in `log`. `wrong` is a call and the part of what it returns that
    is replaced by something else. Whether that was possible."""
    done = wrong is None
    for i, f in enumerate(g.fns):
        req, ens = ("bool", False), ("bool", True)
        for k, (j, args, out) in enumerate(log):
            if j != i or any(c[:2] == [j, args] for c in log[:k]):
                continue
            both = lambda items: functools.reduce(lambda a, b: ("&&", a, b), items, ("bool", True))
            req = ("||", req, both(claim(g, ("name", n), t, v) for (n, t, _), v in zip(f["params"], args)))
            if out is None:
                continue
            case = both(claim(g, ("old", n) if m else ("name", n), t, v) for (n, t, m), v in zip(f["params"], args))
            parts = [(("result",), f["ret"], out[0])]
            parts += [(("final", n), t, v) for (n, t), v in zip([(n, t) for n, t, m in f["params"] if m == "ref"], out[1])]
            if wrong and wrong[0] == k and wrong[1] < len(parts):
                e, t, v = parts[wrong[1]]
                for _ in range(40):
                    other = near(g, t, v)
                    if other != v:
                        parts[wrong[1]] = (e, t, other)
                        done = True
                        break
            ens = ("&&", ens, ("==>", case, both(claim(g, *p) for p in parts)))
        f["req"], f["ens"] = req, ens
    return done


def proof(seed):
    """Variants of a program: whether it is right, what was done to it, and its text."""
    g = Gen(seed, proof=True).proof_program()
    last = len(g.fns) - 1
    (kind, _), *_ = outcome(g, last, [g.value(t) for _, t, _ in g.fns[last]["params"]])
    if not g.parts_ok:
        return g, []
    log = [list(c) for c in g.log]
    if kind == "fault":
        contracts(g, log)
        return g, [(False, "faults", g.text())]
    texts = []
    how = "with" if g.borrows else "without"
    contracts(g, log)
    # A `prove` has to hold in every call, so there is none if the function calls itself.
    after = g.snap[2] if sum(c[0] == last for c in log) == 1 else None
    if after:
        g.snap.append(functools.reduce(lambda a, b: ("&&", a, b), [claim(g, ("name", n), t, after[n]) for n, (t, _) in g.snap[1].items()]))
    texts.append((True, f"true, {how} write-back", g.text()))
    if after:
        n = g.r.choice(list(after))
        other = near(g, g.snap[1][n][0], after[n])
        if other != after[n]:
            good = g.snap[3]
            g.snap[3] = claim(g, ("name", n), g.snap[1][n][0], other)
            texts.append((False, f"wrong `prove`, {how} write-back", g.text()))
            g.snap[3] = good
    for _ in range(3):
        k = g.r.randrange(len(log))
        k = next(j for j, c in enumerate(log) if c[:2] == log[k][:2])
        refs = sum(m == "ref" for _, _, m in g.fns[log[k][0]]["params"])
        part = g.r.randint(0, refs)
        if contracts(g, log, (k, part)):
            texts.append((False, f"wrong {'result' if part == 0 else 'final value'} of {'the first' if k == 0 else 'an inner'} call", g.text()))
    return g, texts


def claim(g, e, t, v):
    """That `e` is the value `v`. Arrays can't be written in a specification."""
    if not has_array(g, t):
        return ("cmp", "==", e, g.const(t, v))
    if t[0] == "arr":
        c = ("cmp", "==", ("len", e), ("lit", I64, len(v[1])))
        for i, x in enumerate(v[1]):
            x = ("bool", x) if t[1] == BOOL else ("lit", I64, x)
            c = ("&&", c, ("cmp", "==", ("index", e, ("lit", I64, i)), x))
        return c
    if t[0] == "enum":
        ts = g.enums[t[1]][v[2]]
        names = [g.fresh() for _ in ts]
        c = ("bool", True)
        for n, x, y in zip(names, ts, v[3]):
            c = ("&&", c, claim(g, ("name", n), x, y))
        arms = [(v[2], [(False, n) for n in names], ("value", c))]
        if len(g.enums[t[1]]) > 1:
            arms.append((None, [], ("value", ("bool", False))))
        return ("match", e, t[1], arms)
    c = ("bool", True)
    for i, (l, x) in enumerate(g.fields(t)):
        c = ("&&", c, claim(g, ("field", e, l, i), x, v[1][i]))
    return c


def has_array(g, t):
    if t[0] == "enum":
        return any(has_array(g, x) for v in g.enums[t[1]] for x in v)
    return t[0] == "arr" or any(has_array(g, x) for _, x in g.fields(t))


def near(g, t, v):
    """`v` with one small change, or `v` itself."""
    r = g.r
    if t[0] == "int":
        n = v + r.choice([-1, 1])
        return n if t[2] <= n <= t[3] else v
    if t == BOOL:
        return not v
    if t[0] == "arr":
        if v[1] and r.random() < 0.7:
            i = r.randrange(len(v[1]))
            return ("arr", v[1][:i] + (near(g, t[1], v[1][i]),) + v[1][i + 1:])
        return ("arr", v[1] + (g.value(t[1]),))
    vs = v[3] if t[0] == "enum" else v[1]
    ts = g.enums[t[1]][v[2]] if t[0] == "enum" else [x for _, x in g.fields(t)]
    k = r.random()
    if t[0] == "enum" and (k < 0.3 or not vs):
        # Another variant, with the same fields if there is one.
        same = [i for i, u in enumerate(g.enums[t[1]]) if u == ts and i != v[2]]
        if same:
            return ("var", t[1], r.choice(same), vs)
        return g.value(t)
    if k < 0.6 and len(vs) > 1:
        i, j = r.sample(range(len(vs)), 2)
        if ts[i] == ts[j]:
            vs = list(vs)
            vs[i], vs[j] = vs[j], vs[i]
            return (*v[:-1], tuple(vs))
    i = r.randrange(len(vs))
    return (*v[:-1], vs[:i] + (near(g, ts[i], vs[i]),) + vs[i + 1:])


def check_proofs(seed):
    try:
        g, texts = proof(seed)
    except TooLong:
        return {"too long": 1}, []
    if not g.parts_ok:
        return {"skipped: large types": 1}, []
    n, bad = {}, []
    for truth, what, text in texts:
        path = write(text)
        try:
            r = call(TROTH, "prove", path)
        finally:
            os.unlink(path)
        if r.returncode == 2 or "error" in r.stderr:
            if any(code in r.stderr for code in ("too-large]", "too-deep]", "unreachable-code]")):
                n["skipped: doesn't compile"] = n.get("skipped: doesn't compile", 0) + 1
                continue
            bad.append(f"seed {seed}: {what}: {r.stderr[:600]}\n{text}")
            continue
        key = f"{what}: {'accepted' if r.returncode == 0 else 'not accepted'}"
        n[key] = n.get(key, 0) + 1
        if r.returncode == 0 and truth is False:
            bad.append(f"ACCEPTED AND FALSE, seed {seed}: {what}\n{text}")
    return n, bad


def main(what, first, last=None):
    if what in ("show", "show-proof"):
        for t in [(None, "", Gen(int(first)).program().text())] if what == "show" else proof(int(first))[1]:
            print(f"// {t[1]}\n{t[2]}")
        return 0
    total, bad = {}, []
    with ThreadPoolExecutor(6) as pool:
        for n, b in pool.map({"run": check_runs, "prove": check_proofs}[what], range(int(first), int(last))):
            bad += b
            for k, v in n.items():
                total[k] = total.get(k, 0) + v
    for k in sorted(total):
        print(f"{total[k]:7} {k}")
    for b in bad[:int(os.environ.get("SHOW", 3))]:
        print(b)
    print(f"{len(bad)} disagreements")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
