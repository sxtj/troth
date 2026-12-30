#!/usr/bin/env python3
"""Random source programs with many arrays that are shared, changed, moved in loops and branches, and passed twice.

    arrays.py DIR FIRST COUNT      writes DIR/SEED.troth, with lines `// call: FUNCTION CORE-ARGUMENTS`
"""
import random, sys

INTS = {f"{s}{b}": ((-(1 << b - 1), (1 << b - 1) - 1) if s == "i" else (0, (1 << b) - 1)) for s in "iu" for b in (8, 16, 32, 64)}
SMALL = 6


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.structs, self.enums, self.fns = [], [], []
        self.lines = []

    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    def int_ty(self):
        return self.r.choice(["i64", "u64", "u8", "i8"] * 2 + list(INTS))

    def arr_ty(self):
        return ("arr", self.r.choice(self.elems))

    def ty(self, d=1):
        x = self.r.random()
        if x < .5: return self.arr_ty()
        if x < .7: return self.int_ty()
        if x < .75: return "bool"
        if d and x < .87 and self.structs: return ("struct", self.r.randrange(len(self.structs)))
        if d and x < .95 and self.enums: return ("enum", self.r.randrange(len(self.enums)))
        if d: return ("tuple", tuple(self.ty(0) for _ in range(self.r.randint(2, 3))))
        return self.arr_ty()

    def show(self, t):
        if isinstance(t, str): return t
        k, x = t
        return {"arr": lambda: f"[{x}]", "struct": lambda: f"S{x}", "enum": lambda: f"E{x}", "tuple": lambda: "(" + ", ".join(map(self.show, x)) + ")"}[k]()

    # Expressions. `env` is a list of (text, type, can be assigned). `pure` leaves out calls and what a loop condition can't have.
    def places(self, env, t):
        out = []
        for text, u, m in env:
            if u == t: out.append((text, m))
            if isinstance(u, tuple) and u[0] == "struct":
                out += [(f"{text}.{f}", m) for f, v in self.structs[u[1]] if v == t]
        return out

    def arrays(self, env):
        return [(p, ("arr", e), m) for e in self.elems + ["bool"] for p, m in self.places(env, ("arr", e))]

    def literal(self, t):
        lo, hi = INTS[t]
        x = self.r.random()
        n = self.r.randint(0, SMALL) if x < .8 else self.r.choice([lo, hi, hi - 1, lo + 1]) if x < .92 else self.r.randint(max(lo, -100), min(hi, 100))
        return f"({n})" if n < 0 else str(n)

    def index(self, env, a, pure, d):
        x = self.r.random()
        ks = [t for t, u, m in env if t[0] == "k"]
        inside = f" % {a}.len()" if self.r.random() < .93 else ""
        if ks and x < .5: return self.r.choice(ks) + inside
        if x < .75: return str(self.r.randint(0, 3)) + inside
        if x < .95 and d > 0: return f"({self.expr(env, 'u64', d - 1, pure)}) % {a}.len()"
        return self.expr(env, self.r.choice(["u64", "i64", "u8"]), max(d - 1, 0), pure)

    def expr(self, env, t, d, pure=False):
        r = self.r
        own = [p for p, _ in self.places(env, t)]
        if not pure and d > 0 and r.random() < .22:
            c = self.call(env, t, d)
            if c: return c
        if not pure and d > 0 and r.random() < .12:
            return f"(if {self.cond(env, d - 1)} {{ {self.expr(env, t, d - 1)} }} else {{ {self.expr(env, t, d - 1)} }})"
        if t == "bool":
            bools = [f"{p}[{self.index(env, p, pure, 0)}]" for p, u, _ in self.arrays(env) if u[1] == "bool"]
            if bools and r.random() < .3: return r.choice(bools)
            if own and r.random() < .5: return r.choice(own)
            return r.choice(["true", "false"]) if d == 0 else self.cond(env, d - 1, pure)
        if isinstance(t, str):
            x = r.random()
            if d == 0 or x < .15: return r.choice(own) if own and r.random() < .7 else self.literal(t)
            items = [p for p, u, _ in self.arrays(env) if u[1] == t]
            if items and x < .45:
                a = r.choice(items)
                return f"{a}[{self.index(env, a, pure, d)}]"
            if t == "u64" and x < .6 and self.arrays(env): return r.choice(self.arrays(env))[0] + ".len()"
            if x < .72: return f"({self.expr(env, self.int_ty(), d - 1, pure)} as {t})"
            a, b = self.expr(env, t, d - 1, pure), self.expr(env, t, d - 1, pure)
            op = r.choice("+++-*/%")
            if op in "/%" and r.random() < .7: b = str(r.randint(1, 5))
            return f"({a} {op} {b})"
        k, x = t
        if own and r.random() < .65: return r.choice(own)
        if k == "arr":
            if r.random() < .6 and d > 0: return f"[{self.expr(env, x, d - 1)}; {r.choice([0, 1, 2, 3, 5, 9, 9])}]"
            return "[" + ", ".join(self.expr(env, x, max(d - 1, 0)) for _ in range(r.randint(1, 4))) + "]"
        if k == "tuple": return "(" + ", ".join(self.expr(env, u, max(d - 1, 0)) for u in x) + ")"
        if k == "struct": return f"S{x} {{ " + ", ".join(f"{f}: {self.expr(env, u, max(d - 1, 0))}" for f, u in self.structs[x]) + " }"
        v = r.randrange(len(self.enums[x]))
        tys = self.enums[x][v]
        return f"E{x}::A{v}" + ("(" + ", ".join(self.expr(env, u, max(d - 1, 0)) for u in tys) + ")" if tys else "")

    def cond(self, env, d, pure=False):
        r = self.r
        x = r.random()
        if d > 0 and x < .25: return f"({self.cond(env, d - 1, pure)} {r.choice(['&&', '||'])} {self.cond(env, d - 1, True)})"
        if x < .3: return f"!({self.cond(env, max(d - 1, 0), pure)})"
        if x < .4 and self.places(env, "bool"): return r.choice(self.places(env, "bool"))[0]
        t = self.int_ty()
        own = [p for p, _ in self.places(env, t)]
        a = r.choice(own) if own else f"({r.randint(0, SMALL)} as {t})"
        return f"({a} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {self.expr(env, t, d, pure)})"

    def call(self, env, t, d):
        """A call that returns `t`. Functions defined later or this one again need `d`, so that they end."""
        fs = [f for f in self.fns if f[2] == t]
        if not fs: return None
        name, params, _, at = self.r.choice(fs)
        if at >= self.at:
            if not self.deep: return None
            rank = "d - 1"
        else:
            rank = "d"
        args, lent = [rank], []
        for u, by_ref in params:
            if not by_ref:
                args.append(self.expr(env, u, max(d - 1, 0)))
                continue
            # Elements too, but only one place of each variable, so that they don't overlap.
            places = [p for p, m in self.places(env, u) if m]
            if isinstance(u, str): places += [f"{p}[{self.index(env, p, True, 0)}]" for p, v, m in self.arrays(env) if m and v[1] == u] * 2
            root = lambda p: p.split(".")[0].split("[")[0]
            # Two elements of one array are fine, and an `assert` if they are the same one.
            places = [p for p in places if all(root(p) != root(q) or p != q and p[-1:] == q[-1:] == "]" and p.split("[")[0] == q.split("[")[0] for q in lent)]
            if not places: return None
            p = self.r.choice(places)
            lent.append(p)
            args.append(f"&mut {p}")
        return f"{name}({', '.join(args)})"

    # Statements.
    def block(self, env, size, d, loops):
        env = list(env)
        return " ".join(self.stmt(env, d, loops) for _ in range(size))

    def stmt(self, env, d, loops):
        r = self.r
        x = r.random()
        arrays = [(p, u) for p, u, m in self.arrays(env) if m]
        if x < .25 and arrays:
            a, u = r.choice(arrays)
            i = self.index(env, a, False, 1)
            s = f"{a}[{i}] = {self.expr(env, u[1], 2)};"
            return f"if {a}.len() > {r.randint(0, 3)} {{ {s} }}" if r.random() < .8 else s
        if x < .42:
            own = [(t, u) for t, u, m in env if m and t[0] != "k"]
            own = [(p, u) for p, u in arrays if r.random() < .8] or own
            if own:
                p, u = r.choice(own)
                return f"{p} = {self.expr(env, u, 2)};"
        if x < .52 and len(arrays) > 1:
            a, u = r.choice(arrays)
            same = [p for p, v in arrays if v == u and p != a]
            if same:
                b, t = r.choice(same), self.name("v")
                return f"let {t} = {a}; {a} = {b}; {b} = {t};"
        if x < .62:
            t = self.ty()
            v, m = self.name("v"), r.random() < .8
            s = f"let {'mut ' if m else ''}{v}: {self.show(t)} = {self.expr(env, t, 2)};"
            env.append((v, t, m))
            return s
        if x < .68:
            tuples = [f for f in self.fns if isinstance(f[2], tuple) and f[2][0] == "tuple"]
            if tuples:
                t = r.choice(tuples)[2]
                e = self.expr(env, t, 2)
                names = [self.name("v") for _ in t[1]]
                env += [(v, u, True) for v, u in zip(names, t[1])]
                return f"let ({', '.join('mut ' + v for v in names)}) = {e};"
        if x < .74:
            units = [c for c in [self.call(env, f[2], 1) for f in self.fns] if c]
            if units: return r.choice(units) + ";"
        if x < .78 and self.deep is False:
            self.deep = True
            s = self.block(env, r.randint(1, 2), max(d - 1, 0), loops)
            self.deep = False
            return f"if d > 0 {{ {s} }}"
        if x < .81: return f"if {self.cond(env, 1)} {{ return {self.expr(env, self.ret, 1)}; }}"
        if x < .82: return f"assert {self.cond(env, 1)};"
        if x < .86 and self.enums:
            e = r.randrange(len(self.enums))
            arms = []
            for v, tys in enumerate(self.enums[e]):
                names = [self.name("v") for _ in tys]
                inner = env + [(n, u, True) for n, u in zip(names, tys)]
                arms.append(f"E{e}::A{v}" + (f"({', '.join('mut ' + n for n in names)})" if tys else "") + f" => {{ {self.block(inner, r.randint(0, 2), max(d - 1, 0), loops)} }}")
            return f"match {self.expr([v for v in env if v[1] == ('enum', e)], ('enum', e), 0) if any(v[1] == ('enum', e) for v in env) else self.lit_enum(env, e)} {{ {' '.join(arms)} }}"
        if d > 0 and x < .93:
            return f"if {self.cond(env, 1)} {{ {self.block(env, r.randint(1, 3), d - 1, loops)} }}" + (f" else {{ {self.block(env, r.randint(1, 3), d - 1, loops)} }}" if r.random() < .6 else "")
        if d > 0 and loops < 2:
            k = self.name("k")
            cond = f"{k} < {r.randint(1, 5)}" + (f" && {self.cond(env, 1, True)}" if r.random() < .3 else "")
            inner = env + [(k, "u64", False)]
            return f"let mut {k}: u64 = 0; while {cond} {{ {self.block(inner, r.randint(1, 4), d - 1, loops + 1)} {k} = {k} + 1; }}"
        return ""

    def lit_enum(self, env, e):
        v = self.name("v")
        return f"E{e}::A{self.r.randrange(1)}" if not self.enums[e][0] else f"(if true {{ {self.expr(env, ('enum', e), 1)} }} else {{ {self.expr(env, ('enum', e), 1)} }})"

    def program(self):
        r = self.r
        self.elems = r.sample(list(INTS) + ["bool"], 2)
        out = []
        for i in range(r.randint(0, 2)):
            fields = [(f"f{j}", self.ty(0)) for j in range(r.randint(1, 3))]
            self.structs.append(fields)
            out.append(f"struct S{i} {{ " + ", ".join(f"{f}: {self.show(t)}" for f, t in fields) + " }")
        for i in range(r.randint(0, 1)):
            vs = [[self.ty(0) for _ in range(r.randint(0, 2))] for _ in range(r.randint(1, 4))]
            self.enums.append(vs)
            out.append(f"enum E{i} {{ " + ", ".join(f"A{j}" + (f"({', '.join(map(self.show, t))})" if t else "") for j, t in enumerate(vs)) + " }")
        count = r.randint(2, 5)
        for at in range(count):
            params = [(self.ty(), r.random() < .45) for _ in range(r.randint(1, 3))]
            if r.random() < .25: params += [(r.choice(self.elems), True)] * 2
            ret = self.ty() if r.random() < .8 else ("tuple", (self.arr_ty(),) * 2)
            self.fns.append((f"g{at}", params, ret, at))
        for name, params, ret, at in list(self.fns):
            self.at, self.ret, self.deep = at, ret, False
            env = [(f"p{j}", t, True) for j, (t, _) in enumerate(params)]
            text = ", ".join(["d: u8"] + [f"{'' if by else 'mut '}{v}: {'&mut ' if by else ''}{self.show(t)}" for (v, t, _), (_, by) in zip(env, params)])
            body = ""
            for j in range(2):
                t = self.arr_ty()
                body += f"let mut b{j}: {self.show(t)} = {self.expr(env, t, 1)}; "
                env.append((f"b{j}", t, True))
            top = list(env)
            body += " ".join(self.stmt(top, 2, 0) for _ in range(r.randint(1, 5)))
            out.append(f"fn {name}({text}) -> {self.show(ret)} {{ {body} {self.expr(top, ret, 1)} }}")
        # The entry has parameters as in core, and returns every variable.
        self.at, self.deep = count, False
        params = [self.arr_ty(), self.arr_ty(), self.int_ty()]
        env = [(f"p{j}", t, True) for j, t in enumerate(params)]
        body = ""
        for j in range(3):
            t = self.arr_ty() if j else params[0]
            body += f"let mut a{j}: {self.show(t)} = {self.expr(env, t, 1)}; "
            env.append((f"a{j}", t, True))
        self.ret = ("tuple", tuple(t for _, t, _ in env) + (env[0][1],))
        top = list(env)
        body += " ".join(self.stmt(top, 3, 0) for _ in range(r.randint(3, 9)))
        out.append(f"fn entry(d: u8, " + ", ".join(f"mut p{j}: {self.show(t)}" for j, t in enumerate(params)) + f") -> {self.show(self.ret)} {{ {body} ({', '.join(v for v, _, _ in env)}, p0) }}")
        calls = []
        for _ in range(6):
            args = []
            for t in params:
                one = lambda t: r.choice([0, 1]) if t == "bool" else r.choice([r.randint(0, SMALL)] * 4 + list(INTS[t]))
                args.append("(arr" + "".join(f" {one(t[1])}" for _ in range(r.choice([0, 1, 3, 4, 7, 7, 20]))) + ")" if isinstance(t, tuple) else str(one(t)))
            calls.append(f"// call: entry {r.randint(0, 3)} {' '.join(args)}")
        return "\n".join(calls + out) + "\n"


if __name__ == "__main__":
    folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, first + count):
        with open(f"{folder}/{seed}.troth", "w") as f:
            f.write(Gen(seed).program())
