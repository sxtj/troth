#!/usr/bin/env python3
"""A second opinion on indices in contracts: random clauses, evaluated here, by `trothck run`, by the interpreter and proved.

    export TROTH=.. OLD=.. TROTHCK=.. INTERP=..      see README.md
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/indices/oracle.py run FIRST LAST
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/indices/oracle.py prove FIRST LAST
    python3 research/reviews/indices/oracle.py show SEED

A clause holds if it is true, with 0 for an index outside of an array, and if evaluating it needs no such index: `&&`,
`||`, `==>`, `if` and `match` need only the parts that they come to, a quantifier needs every value of its variable. This
is written from LANGUAGE_SPEC.md and the claims of the change, not from its code, and works on the generated syntax with names.

`run`   - `ens` in `trothck run` must be exactly that, for every clause and input.
        - the tree of `ensures` is the one of OLD, or `(and CONDITION OLD)`. CONDITION is also what `prove`, `invariant`
          and the ghost `prove` for `requires` have, and `req` is the same as in OLD.
        - INTERP (interp.rs of this folder) gives the same for `ensures`, `requires`, `prove` and `invariant`.
`prove` - a function that `troth prove` accepts has no input here that breaks its clause. Lists functions that OLD proves
          and TROTH doesn't although no input here breaks the clause.
Exit code 1 if anything disagrees.
"""
import json, os, random, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

TROTH, OLD, TROTHCK, INTERP = (os.environ.get(n, "") for n in ("TROTH", "OLD", "TROTHCK", "INTERP"))
INPUTS = int(os.environ.get("INPUTS", 40))
INT, BOOL = "int", "bool"
RANGES = {"u8": (0, 255), "u64": (0, 2**64 - 1), "i8": (-128, 127), "i64": (-2**63, 2**63 - 1)}


class TooLong(Exception):
    pass


# Types: "u8" .. "i64", "int" (only in clauses), "bool", ("arr", t), ("enum", i), "struct", ("tup", (t..))

class Gen:
    def __init__(self, seed):
        self.r = r = random.Random(seed)
        self.more = seed // 1000 % 2  # Half of the programs have more quantifiers, and more matches on what isn't a variable.
        field = lambda: r.choice(["u64", "u64", "u8", "i8", BOOL, ("arr", "u8"), ("arr", "u8"), ("arr", "u64"),
                                  ("tup", ("u64", ("arr", "u8"))), "struct"])
        self.struct = [r.choice(["u64", ("arr", "u8"), BOOL]) for _ in range(r.randint(1, 3))]
        self.enums = [[[field() for _ in range(r.choice([0, 1, 1, 2, 3]))] for _ in range(n)] for n in (1, 2, 3, 5)]
        self.enums[0][0] = self.enums[0][0] or ["u64"]
        if r.random() < 0.5:
            self.enums[2][r.randrange(3)] = [("enum", r.randrange(2)), "u64"]
        self.specs = []
        for i in range(r.randint(1, 4)):
            params = [(f"p{k}", self.ty()) for k in range(r.randint(1, 3))]
            params[0] = ("p0", ("arr", r.choice(["u8", "u8", "u64"])))
            ret = r.choice([BOOL, BOOL, INT, INT, INT, ("arr", "u8"), ("enum", r.randrange(4))])
            body = self.expr(ret, [(("var", x), t) for x, t in params], 3, 0)
            self.specs.append((f"s{i}", params, ret, body))
        self.fns = [self.function(i) for i in range(5)]

    def ty(self):
        r = self.r
        return r.choice(["u64", "u64", "u64", "i8", "u8", BOOL, ("arr", "u8"), ("arr", "u8"), ("arr", "u64"), ("arr", BOOL),
                         ("enum", r.randrange(4)), ("enum", r.randrange(4)), "struct", ("tup", ("u64", ("arr", "u8")))])

    def function(self, i):
        """(name, params, reference?, body, return type, clauses, positions?)"""
        r = self.r
        params = [(f"p{k}", self.ty()) for k in range(r.randint(1, 3))]
        if not any(t[0] == "arr" for _, t in params):
            params.append((f"p{len(params)}", ("arr", "u8")))
        env = [(("var", x), t) for x, t in params]
        if i < 3:
            return (f"f{i}", params, None, None, [self.clause(env)], True)
        ref = r.choice([[1], [], [2, 0, 1], None])
        back = r.choice(params)
        env += [(("old", "m"), ("arr", "u8")), (("final", "m"), ("arr", "u8")), (("result",), back[1])]
        return (f"f{i}", params, ("m", ref), back, [self.clause(env) for _ in range(r.randint(1, 4))], False)

    def clause(self, env):
        return self.expr(BOOL, env, self.r.randint(2, 5), 0)

    # Expressions

    def some(self, env, t):
        """A variable of this type, or a part of one."""
        out = []
        for e, u in env:
            out += self.parts(e, u, 2)
        out = [e for e, u in out if u == t or t == INT and u in RANGES]
        return self.r.choice(out) if out else None

    def parts(self, e, t, depth):
        yield e, t
        if depth and (t == "struct" or t[0] == "tup"):
            for i, u in enumerate(self.struct if t == "struct" else t[1]):
                yield from self.parts(("fld", e, i, f"g{i}" if t == "struct" else str(i)), u, depth - 1)

    def index(self, env, d, n):
        r = self.r
        arrays = [t for t in (("arr", "u8"), ("arr", "u8"), ("arr", "u64")) if self.some(env, t)] or [("arr", "u8")]
        a = self.expr(r.choice(arrays), env, d - 1 if r.random() < 0.3 else 0, n)
        k = r.random()
        i = (self.expr(INT, env, d - 1, n) if k < 0.4 else ("int", r.randint(-1, 2)) if k < 0.5 else
             ("bin", "-", ("len", a), ("int", 1)) if k < 0.6 else self.some(env, INT) or ("int", 0))
        return a, i

    def expr(self, t, env, d, n):
        r = self.r
        if d <= 0:
            v = self.some(env, t)
            if v and r.random() < 0.85:
                return v
            if t[0] == "arr" and not v:
                # There may be none, and a specification can't make one: take one from the outside.
                raise NoArray
            return self.literal(t, env, n) if t[0] != "arr" else v
        k = r.random()
        if k < 0.10 and t not in RANGES:
            return ("ite", self.expr(BOOL, env, d - 1, n), self.expr(t, env, d - 1, n), self.expr(t, env, d - 1, n))
        if k < 0.24 and t not in RANGES:
            return self.match(t, env, d, n)
        if k < 0.36:
            fs = [f for f in self.specs if f[2] == t or t == INT and f[2] in RANGES]
            if fs:
                f = r.choice(fs)
                return ("call", f[0], [self.expr(INT if u in RANGES else u, env, d - 1, n) for _, u in f[1]])
        if t == BOOL:
            return self.formula(env, d, n)
        if t == INT:
            k = r.random()
            if k < 0.5:
                return ("idx", *self.index(env, d, n))
            if k < 0.6:
                return ("len", self.expr(("arr", r.choice(["u8", "u8", "u64"])), env, d - 1, n)) if self.some(env, ("arr", "u8")) and self.some(env, ("arr", "u64")) else ("int", 1)
            if k < 0.65:
                return ("neg", self.expr(INT, env, d - 1, n))
            if k < 0.72:
                return ("bin", r.choice("/%"), self.expr(INT, env, d - 1, n), ("int", r.randint(1, 3)))
            return ("bin", r.choice("+-*"), self.expr(INT, env, d - 1, n), self.expr(INT, env, d - 1, n))
        if t[0] == "enum" and r.random() < 0.5:
            i = r.randrange(len(self.enums[t[1]]))
            return ("variant", t[1], i, [self.expr(INT if u in RANGES else u, env, d - 1, n) for u in self.enums[t[1]][i]])
        if t == "struct" and r.random() < 0.5:
            return ("struct", [self.expr(INT if u in RANGES else u, env, d - 1, n) for u in self.struct])
        if t[0] == "tup" and r.random() < 0.5:
            return ("tup", [self.expr(INT if u in RANGES else u, env, d - 1, n) for u in t[1]])
        return self.expr(t, env, 0, n)

    def formula(self, env, d, n):
        r = self.r
        k = 0.3 if self.more and r.random() < 0.4 else r.random()
        if k < 0.2:
            a, i = self.index(env, d, n)
            g = ("bin", "<", i, ("len", a))
            if r.random() < 0.7:
                g = ("bin", "&&", ("bin", "<=", ("int", 0), i), g)
            p = ("bin", r.choice(["==", "<=", "!="]), ("idx", a, i), self.expr(INT, env, d - 2, n))
            return ("bin", "||", ("not", g), p) if r.random() < 0.3 else ("bin", r.choice(["&&", "==>", "==>"]), g, p)
        if k < 0.38:
            x = f"q{n}"
            hi = ("len", self.expr(("arr", "u8"), env, 0, n)) if self.some(env, ("arr", "u8")) and r.random() < 0.6 else self.expr(INT, env, d - 2, n)
            if self.more and r.random() < 0.3:
                hi = ("bin", "+", hi, ("int", 1))
            lo = ("int", r.choice([0, 0, 0, 1, -1])) if r.random() < 0.8 else self.expr(INT, env, d - 2, n)
            return ("quant", r.choice(["forall", "exists"]), x, lo, hi, self.expr(BOOL, [*env, (("var", x), INT), (("var", x), INT)], d - 1, n + 1))
        if k < 0.62:
            return ("bin", r.choice(["&&", "||", "==>"]), self.expr(BOOL, env, d - 1, n), self.expr(BOOL, env, d - 1, n))
        if k < 0.68:
            return ("not", self.expr(BOOL, env, d - 1, n))
        if k < 0.78:
            t = r.choice(["struct", ("enum", r.randrange(4)), ("arr", "u8"), BOOL])
            return ("bin", r.choice(["==", "!="]), self.expr(t, env, d - 1, n), self.expr(t, env, d - 1, n))
        if k < 0.82 and self.some(env, ("arr", "u8")):
            return ("perm", self.expr(("arr", "u8"), env, d - 1, n), self.expr(("arr", "u8"), env, d - 1, n))
        if k < 0.86 and self.some(env, ("arr", BOOL)):
            return ("idx", self.some(env, ("arr", BOOL)), self.expr(INT, env, d - 2, n), "of booleans")
        return ("bin", r.choice(["==", "!=", "<", "<=", ">", ">="]), self.expr(INT, env, d - 1, n), self.expr(INT, env, d - 1, n))

    def match(self, t, env, d, n):
        r = self.r
        e = r.randrange(4)
        value = self.expr(("enum", e), env, d - 1 if r.random() < 0.4 + 0.4 * self.more else 0, n)
        count = len(self.enums[e])
        named = sorted(r.sample(range(count), r.choice([count, count, r.randint(0, count - 1)])), key=lambda _: r.random())
        arms = []
        for i in named:
            names = [f"m{n}_{k}" if r.random() < 0.85 else None for k in range(len(self.enums[e][i]))]
            inner = env + [(("var", x), u) for x, u in zip(names, self.enums[e][i]) if x] * 2
            arms.append((i, names, self.expr(t, inner, d - 1, n + 1)))
        if len(named) < count:
            arms.append((None, [], self.expr(t, env, d - 1, n + 1)))
        return ("match", value, e, arms)

    def literal(self, t, env, n):
        r = self.r
        if t == BOOL:
            return ("bool", r.random() < 0.5)
        if t == INT or t in RANGES:
            return ("int", r.randint(0, 3))
        sub = lambda u: self.expr(INT if u in RANGES else u, env, 0, n)
        if t[0] == "enum":
            i = r.randrange(len(self.enums[t[1]]))
            return ("variant", t[1], i, [sub(u) for u in self.enums[t[1]][i]])
        return ("struct", [sub(u) for u in self.struct]) if t == "struct" else ("tup", [sub(u) for u in t[1]])

    # Text

    def show_ty(self, t):
        if t[0] == "arr":
            return f"[{t[1]}]"
        if t[0] == "enum":
            return f"E{t[1]}"
        if t[0] == "tup":
            return f"({', '.join(map(self.show_ty, t[1]))})"
        return {"struct": "S", INT: "i64"}.get(t, t)

    def text(self, e):
        s, k = self.text, e[0]
        if k in ("var", "old", "final"):
            return e[1] if k == "var" else f"{k}({e[1]})"
        if k == "result":
            return "result"
        if k in ("int", "bool"):
            return str(e[1]).lower() if e[1] >= 0 else f"({e[1]})"
        if k in ("neg", "not"):
            return f"({'-' if k == 'neg' else '!'}{s(e[1])})"
        if k == "bin":
            return f"({s(e[2])} {e[1]} {s(e[3])})"
        if k == "perm":
            return f"permutation({s(e[1])}, {s(e[2])})"
        if k == "idx":
            return f"{s(e[1])}[{s(e[2])}]"
        if k == "len":
            return f"{s(e[1])}.len()"
        if k == "fld":
            return f"{s(e[1])}.{e[3]}"
        if k == "ite":
            return f"(if {s(e[1])} {{ {s(e[2])} }} else {{ {s(e[3])} }})"
        if k == "quant":
            return f"({e[1]} {e[2]} in {s(e[3])}..{s(e[4])}: {s(e[5])})"
        if k == "call":
            return f"{e[1]}({', '.join(map(s, e[2]))})"
        if k == "tup":
            return f"({', '.join(map(s, e[1]))})"
        if k == "struct":
            return "(S { " + ", ".join(f"g{i}: {s(x)}" for i, x in enumerate(e[1])) + " })"
        if k == "variant":
            return f"E{e[1]}::V{e[1]}{e[2]}" + (f"({', '.join(map(s, e[3]))})" if e[3] else "")
        assert k == "match"
        arms = ""
        for i, names, body in e[3]:
            fields = f"({', '.join(x or '_' for x in names)})" if names else ""
            arms += ("_" if i is None else f"E{e[2]}::V{e[2]}{i}{fields}") + f" => {s(body)}, "
        return f"(match {s(e[1])} {{ {arms}}})"

    def head(self):
        out = "struct S { " + ", ".join(f"g{i}: {self.show_ty(t)}" for i, t in enumerate(self.struct)) + " }\n"
        for e, variants in enumerate(self.enums):
            one = lambda i, ts: f"V{e}{i}" + (f"({', '.join(map(self.show_ty, ts))})" if ts else "")
            out += f"enum E{e} {{ " + ", ".join(one(i, ts) for i, ts in enumerate(variants)) + " }\n"
        for name, params, ret, body in self.specs:
            ps = ", ".join(f"{x}: {self.show_ty(t)}" for x, t in params)
            out += f"spec fn {name}({ps}) -> {self.show_ty(ret)} {{ {self.text(body)} }}\n"
        return out

    def show_fn(self, f):
        name, params, ref, back, clauses, positions = f
        ps = ", ".join(f"{x}: {self.show_ty(t)}" for x, t in params)
        c = ", ".join(map(self.text, clauses))
        if positions:
            return (f"fn {name}({ps}) ensures {{ {c} }} {{ }}\nfn {name}r({ps}) requires {{ {c} }} {{ }}\n"
                    f"fn {name}p({ps}) {{ prove {c}; }}\nfn {name}i({ps}) {{ while false invariant {{ {c} }} {{ }} }}\n")
        new = "" if ref[1] is None else f"m = {ref[1] or '[0; 0]'}; "
        return f"fn {name}({ps}, m: &mut [u8]) -> {self.show_ty(back[1])} ensures {{ {c} }} {{ {new}{back[0]} }}\n"

    # Values: numbers, booleans, ("arr", (..)), ("tup", (..)), ("variant", e, i, (..))

    def value(self, t):
        r = self.r
        if t in RANGES:
            return r.choice([0, 0, 1, 1, 2, 3, 6] + ([-1, -2] if t[0] == "i" else []))
        if t == BOOL:
            return r.random() < 0.5
        if t[0] == "arr":
            return ("arr", tuple(self.value(t[1]) for _ in range(r.randint(0, 3))))
        if t[0] == "enum":
            i = r.randrange(len(self.enums[t[1]]))
            return ("variant", t[1], i, tuple(map(self.value, self.enums[t[1]][i])))
        return ("tup", tuple(map(self.value, self.struct if t == "struct" else t[1])))

    def leaves(self, t, v):
        """What `trothck run` reads. `None` is a side of a sum that isn't there."""
        if t[0] == "arr":
            return ["(" + " ".join(["arr", *(str(int(x)) for x in (v[1] if v else ()))]) + ")"]
        if t[0] == "enum":
            return self.sum(t[1], range(len(self.enums[t[1]])), v)
        if t == "struct" or t[0] == "tup":
            return [l for i, u in enumerate(self.struct if t == "struct" else t[1]) for l in self.leaves(u, v and v[1][i])]
        return [str(int(v or 0))]

    def sum(self, e, some, v):
        if len(some) == 1:
            return [l for i, u in enumerate(self.enums[e][some[0]]) for l in self.leaves(u, v and v[3][i])]
        half = len(some) // 2
        right = v is not None and v[2] in some[half:]
        return [str(int(right)), *self.sum(e, some[:half], None if right else v), *self.sum(e, some[half:], v if right else None)]

    def rust(self, v):
        """What INTERP reads."""
        if isinstance(v, bool):
            return f"b {int(v)}"
        if isinstance(v, int):
            return f"i {v}"
        items = v[-1]
        kind = f"v E{v[1]}::V{v[1]}{v[2]} {v[2]}" if v[0] == "variant" else v[0][0]
        return " ".join([kind, str(len(items)), *map(self.rust, items)])

    # Meaning

    def ev(self, e, env, out):
        """`out` gets an entry for every index that is outside."""
        k, ev = e[0], lambda x: self.ev(x, env, out)
        if k in ("var", "result"):
            return env[e[-1]]
        if k in ("old", "final"):
            return env[f"{k} {e[1]}"]
        if k in ("int", "bool"):
            return e[1]
        if k == "neg":
            return -ev(e[1])
        if k == "not":
            return not ev(e[1])
        if k == "bin":
            op, a = e[1], ev(e[2])
            if op == "&&":
                return a and ev(e[3])
            if op == "||":
                return a or ev(e[3])
            if op == "==>":
                return not a or ev(e[3])
            b = ev(e[3])
            if op in "/%":
                q = abs(a) // b * (1 if a >= 0 else -1)
                return q if op == "/" else a - q * b
            if op in "+-*":
                return a + b if op == "+" else a - b if op == "-" else a * b
            return {"==": a == b, "!=": a != b}[op] if op in ("==", "!=") else {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[op]
        if k == "perm":
            a, b = ev(e[1]), ev(e[2])
            return sorted(a[1]) == sorted(b[1])
        if k == "idx":
            a, i = ev(e[1])[1], ev(e[2])
            if 0 <= i < len(a):
                return a[i]
            out.append(e)
            return False if e[3:] else 0
        if k == "len":
            return len(ev(e[1])[1])
        if k == "fld":
            return ev(e[1])[1][e[2]]
        if k == "ite":
            return ev(e[2]) if ev(e[1]) else ev(e[3])
        if k == "quant":
            lo, hi = ev(e[3]), ev(e[4])
            if hi - lo > 40:
                raise TooLong
            vs = [self.ev(e[5], {**env, e[2]: j}, out) for j in range(lo, hi)]
            return all(vs) if e[1] == "forall" else any(vs)
        if k == "call":
            f = next(f for f in self.specs if f[0] == e[1])
            return self.ev(f[3], {x: ev(a) for (x, _), a in zip(f[1], e[2])}, out)
        if k in ("tup", "struct"):
            return ("tup", tuple(map(ev, e[1])))
        if k == "variant":
            return ("variant", e[1], e[2], tuple(map(ev, e[3])))
        v = ev(e[1])
        i, names, body = next(a for a in e[3] if a[0] in (None, v[2]))
        return self.ev(body, {**env, **{x: y for x, y in zip(names, v[3]) if x}}, out)

    def inputs(self, f):
        """(arguments with their types, environment)"""
        _, params, ref, back, _, _ = f
        for _ in range(INPUTS):
            args = [(t, self.value(t)) for _, t in params]
            env = {x: v for (x, _), (_, v) in zip(params, args)}
            if ref:
                old = self.value(("arr", "u8"))
                args.append((("arr", "u8"), old))
                env |= {"old m": old, "final m": old if ref[1] is None else ("arr", tuple(ref[1])), "result": env[back[0]]}
            yield args, env

    def judge(self, f, env):
        """The value of all clauses, whether one of them needs an index that is outside, and whether both are fine."""
        value, bad = True, False
        for c in f[4]:
            out = []
            value &= self.ev(c, env, out)
            bad |= bool(out)
        return value, bad


class NoArray(Exception):
    pass


def generate(seed):
    k = 0
    while True:
        try:
            return Gen(seed * 1000 + k)
        except (NoArray, RecursionError):
            k += 1


def call(*cmd, input=""):
    return subprocess.run(cmd, input=input, capture_output=True, text=True)


def parse(text):
    stack, word = [[]], ""
    for c in text.replace("(", " ( ").replace(")", " ) ").split():
        if c == "(":
            stack.append([])
        elif c == ")":
            stack[-2].append(stack.pop())
        else:
            stack[-1].append(c)
    return stack[0]


def part(fn, name):
    return next(p[1:] for p in fn[2:] if isinstance(p, list) and p[0] == name)


def proves(e, name):
    """Every specification under a node with this name, without the labels around it."""
    out = []
    if isinstance(e, list):
        if e and e[0] == name:
            out.append(e[1] if name == "prove" else e[2])
        for x in e:
            out += proves(x, name)
    return out


def same_trees(g, new, old, fail):
    """Only for functions with one clause."""
    new, old = ({f[1]: f for f in parse(t)[0][1:]} for t in (new, old))
    for f in g.fns:
        name = f[0]
        [n], [o] = part(new[name], "ens"), part(old[name], "ens")
        if len(f[4]) > 1:
            continue
        x = "1" if n == o else n[1] if n[0] == "and" and n[2:] == [o] else None
        if o == "1":
            x = n
        if x is None:
            fail(name, "ensures isn't (and CONDITION OLD)")
            continue
        if not f[5]:
            continue
        for kind, node in (("p", "prove"), ("i", "loop")):
            if proves(new[name + kind][-1], node) != [n]:
                fail(name + kind, "another clause than in ensures")
        if part(new[name + "r"], "req") != part(old[name + "r"], "req") or part(new[name + "r"], "req") != [o]:
            fail(name + "r", "another requires")
        if proves(new[name + "r"][-1], "prove") != ([] if x == "1" else [x]):
            fail(name + "r", "another condition than in ensures")


def check(seed, mode):
    g, bad, count = generate(seed), [], Counter()
    fail = lambda *a: bad.append((seed, *a))
    fns = g.fns
    src = g.head() + "".join(map(g.show_fn, fns))
    with tempfile.TemporaryDirectory() as d:
        path = f"{d}/a.troth"
        open(path, "w").write(src)
        tree = call(TROTH, "tree", path)
        if tree.returncode:
            if "spec-too-large" not in tree.stderr:
                fail("compile", tree.stderr[:400])
            elif call(OLD, "tree", path).returncode == 0:
                count["too large only now"] += 1
            count["not compiled"] += 1
            return bad, count, []
        open(f"{d}/a.tree", "w").write(tree.stdout)
        if mode == "prove":
            return prove(g, path, fail, bad, count)
        same_trees(g, tree.stdout, call(OLD, "tree", path).stdout, fail)
        types = call(TROTHCK, "types", f"{d}/a.tree")
        if types.returncode:
            fail("types", types.stdout + types.stderr)
        names = [f[1] for f in parse(tree.stdout)[0][1:]]
        lines, asked, want = [], [], []
        for f in fns:
            for args, env in g.inputs(f):
                try:
                    value, outside = g.judge(f, env)
                except TooLong:
                    count["long"] += 1
                    continue
                for kind in ("", "r", "p", "i") if f[5] else ("",):
                    i = names.index(f[0] + kind)
                    lines.append(f"(run {i} 1000 ({' '.join(l for t, v in args for l in g.leaves(t, v))}))")
                    asked.append(" ".join([str(i), str(len(args)), *(g.rust(v) for _, v in args)]))
                    want.append((f[0] + kind, kind, value, outside, args))
        ran = call(TROTHCK, "run", f"{d}/a.tree", input="\n".join(lines) + "\n").stdout.splitlines()
        interp = call(INTERP, path, input="\n".join(asked) + "\n").stdout.splitlines()
        if not len(ran) == len(interp) == len(want):
            fail("answers", len(ran), len(interp), len(want))
        for (name, kind, value, outside, args), a, b in zip(want, ran, interp):
            count["runs"] += 1
            count["outside"] += outside
            count["true but outside"] += value and outside
            good = value and not outside
            if kind == "" and "limit" not in a and not a.endswith(f"(ens {str(good).lower()}))"):
                fail(name, "trothck", a, "expected", good, args)
            if kind == "r" and "limit" not in a and f"(req {str(value).lower()})" not in a:
                fail(name, "trothck requires", a, "expected", value, args)
            # requires ensures violations
            expected = {"": f"true {str(good).lower()} 0", "r": f"{str(value).lower()} true {int(value and outside)}",
                        "p": f"true true {int(not good)}", "i": f"true true {int(not good)}"}[kind]
            if b != expected and "err" not in b:
                fail(name, "interp", b, "expected", expected, args)
            count["interp gave up"] += "err" in b
    return bad, count, []


def prove(g, path, fail, bad, count):
    lost = []
    new, old = (call(t, "prove", path, "--json") for t in (TROTH, OLD))
    if new.returncode not in (0, 1) or old.returncode not in (0, 1):
        count["no answer"] += 1
        if "bug in troth" in new.stderr:
            fail("contradiction", new.stderr)
        return bad, count, lost
    new, old = ({f["name"]: f["status"] == "proved" for f in json.loads(o.stdout)["functions"]} for o in (new, old))
    for f in g.fns:
        broken = {"": None, "r": None}
        for args, env in g.inputs(f):
            try:
                value, outside = g.judge(f, env)
            except TooLong:
                continue
            if not value or outside:
                broken[""] = args
            if value and outside:
                broken["r"] = args
        for kind in ("", "r", "p", "i") if f[5] else ("",):
            name, b = f[0] + kind, broken["r" if kind == "r" else ""]
            count["functions"] += 1
            count["proved"] += new[name]
            count["proved by old, breaks here"] += old[name] and b is not None
            count["proved only now"] += new[name] and not old[name]
            if new[name] and b is not None:
                fail(name, "proved, but", b)
            if old[name] and not new[name] and b is None:
                lost.append((name, "; ".join(map(g.text, f[4])), [(x, g.show_ty(t)) for x, t in f[1]]))
    return bad, count, lost


def main():
    if sys.argv[1] == "show":
        g = generate(int(sys.argv[2]))
        print(g.head() + "".join(map(g.show_fn, g.fns)))
        return
    total, failed, seeds = Counter(), 0, range(int(sys.argv[2]), int(sys.argv[3]))
    with ThreadPoolExecutor(4) as pool:
        for seed, (bad, count, lost) in zip(seeds, pool.map(lambda s: check(s, sys.argv[1]), seeds)):
            total += count
            failed += bool(bad)
            for b in bad[:2] if failed < 12 else []:
                print("WRONG", *b)
            for l in lost:
                print("LOST", seed, *l)
    print(dict(total), "programs with a disagreement:", failed)
    sys.exit(failed > 0)


if __name__ == "__main__":
    main()
