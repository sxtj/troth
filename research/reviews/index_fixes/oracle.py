#!/usr/bin/env python3
"""../indices/oracle.py with more: arrays of structs, tuples and enums, long chains of `&&` and `||`, and the same index again and
again under different conditions. The clauses have the spec functions that these need: one that ignores its arguments, a guard, an index.

    export TROTH=.. OLD=.. TROTHCK=.. INTERP=..      see README.md
    python3 tools/limit.py --seconds 110 4 python3 research/reviews/index_fixes/oracle.py run FIRST LAST
    python3 tools/limit.py --seconds 110 4 python3 research/reviews/index_fixes/oracle.py prove FIRST LAST
    python3 research/reviews/index_fixes/oracle.py show SEED

OLD is the same version of Troth without the check of indices. What `run` and `prove` compare is in ../indices/oracle.py.
"""
import importlib.util, os, random, sys
from collections import Counter

spec = importlib.util.spec_from_file_location("indices", os.path.join(os.path.dirname(os.path.abspath(__file__)), "../indices/oracle.py"))
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
INT, BOOL, RANGES, NoArray = base.INT, base.BOOL, base.RANGES, base.NoArray
A8 = ("arr", "u8")
made = Counter()


class Gen(base.Gen):
    def __init__(self, seed):
        self.r = r = random.Random(seed)
        self.more = seed // 1000 % 2
        # `flat` is a struct that an array can have as an element. So are enums 1 and 2 here, and tuples of these.
        self.flat = [r.choice(["u8", "u64", "i8", BOOL]) for _ in range(r.randint(1, 3))]
        small = lambda: r.choice(["u8", "u64", BOOL, "flat"])
        field = lambda: r.choice(["u64", "u8", BOOL, A8, ("arr", "u64"), ("arr", "flat"), ("arr", ("enum", 1)), "struct", "flat"])
        self.enums = [[[f() for _ in range(r.choice([0, 1, 1, 2]))] for _ in range(n)]
                      for n, f in ((1, field), (2, small), (3, small), (5, field))]
        self.enums[0][0] = self.enums[0][0] or ["u64"]
        if r.random() < 0.5:
            self.enums[2][r.randrange(3)] = [("enum", 1), "u8"]
        self.rows = ["flat", ("enum", 1), ("enum", 2), ("tup", ("u8", r.choice(["flat", ("enum", 1), BOOL])))]
        self.struct = [r.choice(["u64", A8, BOOL, ("arr", "flat")]) for _ in range(r.randint(1, 3))]
        a, i = ("var", "a"), ("var", "i")
        safe = ("bin", "&&", ("bin", "<=", ("int", 0), i), ("bin", "<", i, ("len", a)))
        ps = [("a", A8), ("i", "i64")]
        self.specs = [("one", ps, INT, ("int", 1)), ("yes", ps, BOOL, ("bool", True)), ("safe", ps, BOOL, safe),
                      ("at", ps, INT, ("idx", a, i)), ("lost", ps, INT, ("call", "one", [a, ("idx", a, i)])),
                      ("get", ps, INT, ("ite", ("call", "safe", [a, i]), ("idx", a, i), ("int", 0)))]
        for i in range(r.randint(1, 3)):
            params = [(f"p{k}", self.ty()) for k in range(r.randint(1, 3))]
            params[0] = ("p0", ("arr", r.choice(["u8", "u64", *self.rows])))
            ret = r.choice([BOOL, BOOL, INT, INT, A8, "flat", ("enum", r.randrange(4))])
            body = self.expr(ret, [(("var", x), t) for x, t in params], 3, 0)
            self.specs.append((f"s{i}", params, ret, body))
        self.fns = [self.function(i) for i in range(5)]

    def fields(self, t):
        return self.struct if t == "struct" else self.flat if t == "flat" else t[1] if t[0] == "tup" else []

    def ty(self):
        r = self.r
        if r.random() < 0.4:
            return ("arr", r.choice(self.rows))
        return r.choice(["u64", "u64", "u64", "i8", BOOL, A8, A8, ("arr", BOOL), "flat", ("enum", r.randrange(4)), "struct",
                         ("tup", ("u64", A8))])

    def function(self, i):
        r = self.r
        params = [(f"p{k}", self.ty()) for k in range(r.randint(1, 3))]
        params += [(f"p{len(params)}", A8)] if all(t != A8 for _, t in params) else []
        params += [(f"p{len(params)}", "u64")] if all(t != "u64" for _, t in params) else []
        env = [(("var", x), t) for x, t in params]
        if i < 3:
            return (f"f{i}", params, None, None, [self.clause(env)], True)
        # `m` ends as it was, empty, or as one of the parameters.
        like = r.choice([(x, t) for x, t in params if t[0] == "arr"])
        ref = r.choice([None, [], like[0], like[0]])
        back = r.choice(params)
        env += [(("old", "m"), like[1]), (("final", "m"), like[1]), (("result",), back[1])] * 2
        ref = None if ref == [] and like[1][1] not in (*RANGES, BOOL) else ref
        return (f"f{i}", params, ("m", ref, like[1]), back, [self.clause(env) for _ in range(r.randint(1, 4))], False)

    def clause(self, env):
        if self.r.random() < 0.5:
            made["pairs"] += 1
            return self.around([self.pair(env) for _ in range(self.r.choice([1, 1, 2]))], env, self.r.randint(2, 4), 0)
        return super().clause(env)

    # The same index again

    def pair(self, env):
        """An array and an index that are used several times."""
        r = self.r
        t = r.choice([t for t in (("arr", u) for u in ("u8", "u8", "u8", *self.rows)) if self.some(env, t)] or [A8])
        a = self.expr(t, env, r.random() < 0.15, 0)
        i = self.some(env, INT) or ("int", 0)
        k = r.random()
        return a, t, i if k < 0.8 else ("bin", "-", ("len", a), ("int", 1)) if k < 0.9 else ("bin", "+", i, ("int", 1))

    def atom(self, pairs, env, n):
        r = self.r
        a, t, i = r.choice(pairs)
        k = r.random()
        if k < 0.3:
            return ("bin", "<", i, ("len", a))
        if k < 0.35:
            return ("bin", ">=", i, ("len", a))
        if k < 0.4:
            return ("bool", r.random() < 0.5)
        e = ("idx", a, i, t[1])
        if t == A8 and k < 0.7:
            f = r.choice(["one", "yes", "safe", "safe", "at", "lost", "get"])
            e = ("call", f, [a, i])
            if f in ("yes", "safe"):
                return e
            return ("bin", r.choice(["==", ">=", "<", "!="]), e, ("int", r.randint(0, 1)))
        return self.about(e, t[1], n)

    def about(self, e, t, n):
        """A claim about a value of this type."""
        r = self.r
        if t[0] == "enum" and r.random() < 0.6:
            made["matches on elements"] += 1
            i = r.randrange(len(self.enums[t[1]]))
            names = [f"m{n}_{k}" for k in range(len(self.enums[t[1]][i]))]
            parts = [(("var", x), u) for x, u in zip(names, self.enums[t[1]][i])]
            inner = self.about(*r.choice(parts), n + 1) if parts else ("bool", r.random() < 0.5)
            return ("match", e, t[1], [(i, names, inner), (None, [], ("bool", r.random() < 0.5))])
        leaves = [(x, u) for x, u in self.parts(e, t, 3) if u in RANGES or u == BOOL]
        if not leaves or r.random() < 0.15:
            return ("bin", r.choice(["==", "!="]), e, e)
        x, u = r.choice(leaves)
        return x if u == BOOL else ("bin", r.choice(["==", ">=", "<", "!="]), x, ("int", r.randint(0, 1)))

    def around(self, pairs, env, d, n):
        """These indices in many places."""
        r = self.r
        sub = lambda: self.around(pairs, env, d - 1, n)
        if d <= 0:
            return self.atom(pairs, env, n)
        k = r.random()
        if k < 0.45:
            op = r.choice(["&&", "&&", "||", "||", "==>"])
            parts = [self.around(pairs, env, r.choice([0, d - 1] if k else [d - 1, d - 1, 0]), n) for k in range(r.randint(2, 5))]
            made["chains"] += len(parts) > 2
            if op == "==>":
                out = parts.pop()
                while parts:
                    out = ("bin", op, parts.pop(), out)
                return out
            out = parts[0]
            for p in parts[1:]:
                # As a chain, sometimes with parentheses to the right.
                out = ("bin", op, out, p) if r.random() < 0.9 else ("bin", op, p, out)
            return out
        if k < 0.6:
            return ("ite", sub(), sub(), sub())
        if k < 0.7:
            return ("not", sub())
        if k < 0.85:
            a, t, i = r.choice(pairs)
            x = ("var", f"q{n}")
            lo, hi = r.choice([(("int", 0), ("len", a)), (("int", 0), ("bin", "+", ("len", a), ("int", 1))), (("int", 0), ("int", 2)),
                               (i, ("len", a)), (("int", 0), i), (("idx", a, i) if t == A8 else i, ("int", 3))])
            return ("quant", r.choice(["forall", "exists"]), x[1], lo, hi, self.around([*pairs, (a, t, x)], env, d - 1, n + 1))
        if k < 0.93:
            return ("bin", r.choice(["==", "!="]), sub(), sub())
        value = self.expr(("enum", 1), env, 1, n)
        return ("match", value, 1, [(1, [None] * len(self.enums[1][1]), sub()), (0, [None] * len(self.enums[1][0]), sub())])

    # Elements

    def parts(self, e, t, depth):
        yield e, t
        if depth:
            for i, u in enumerate(self.fields(t)):
                yield from self.parts(("fld", e, i, str(i) if t[0] == "tup" else f"g{i}"), u, depth - 1)

    def expr(self, t, env, d, n):
        r = self.r
        if d > 0 and (t in (INT, BOOL) or t in self.rows) and r.random() < 0.2:
            of = r.choice(self.rows)
            wanted = lambda u: u == t or t == INT and u in RANGES
            if self.some(env, ("arr", of)) and any(wanted(u) for _, u in self.parts(None, of, 3)):
                a = self.expr(("arr", of), env, d - 1 if r.random() < 0.2 else 0, n)
                k = r.random()
                i = self.expr(INT, env, d - 1, n) if k < 0.4 else ("int", r.randint(-1, 2)) if k < 0.6 else self.some(env, INT) or ("int", 0)
                made["elements"] += 1
                return r.choice([x for x, u in self.parts(("idx", a, i, of), of, 3) if wanted(u)])
        return super().expr(t, env, d, n)

    def formula(self, env, d, n):
        r = self.r
        if r.random() < 0.1:
            t = ("arr", r.choice(self.rows))
            if self.some(env, t):
                a, b = self.expr(t, env, d - 1, n), self.expr(t, env, d - 1, n)
                made["permutations of rows"] += 1
                return ("perm", a, b) if r.random() < 0.6 else ("bin", r.choice(["==", "!="]), a, b)
        return super().formula(env, d, n)

    def literal(self, t, env, n):
        if t == "flat":
            return ("flat", [self.expr(INT if u in RANGES else u, env, 0, n) for u in self.flat])
        return super().literal(t, env, n)

    # Text

    def show_ty(self, t):
        return f"[{self.show_ty(t[1])}]" if t[0] == "arr" else "F" if t == "flat" else super().show_ty(t)

    def text(self, e):
        if e[0] == "flat":
            return "(F { " + ", ".join(f"g{i}: {self.text(x)}" for i, x in enumerate(e[1])) + " })"
        return super().text(e)

    def head(self):
        return "struct F { " + ", ".join(f"g{i}: {self.show_ty(t)}" for i, t in enumerate(self.flat)) + " }\n" + super().head()

    def show_fn(self, f):
        name, params, ref, back, clauses, positions = f
        if positions:
            return super().show_fn(f)
        ps = ", ".join(f"{x}: {self.show_ty(t)}" for x, t in params)
        zero = "false" if ref[2] == ("arr", BOOL) else "0"
        new = "" if ref[1] is None else f"m = [{zero}; 0]; " if ref[1] == [] else f"m = {ref[1]}; "
        return (f"fn {name}({ps}, m: &mut {self.show_ty(ref[2])}) -> {self.show_ty(back[1])} "
                f"ensures {{ {', '.join(map(self.text, clauses))} }} {{ {new}{back[0]} }}\n")

    # Values

    def value(self, t):
        if t == "flat":
            return ("tup", tuple(map(self.value, self.flat)))
        return super().value(t)

    def leaves(self, t, v):
        if t[0] == "arr" and t[1] not in (*RANGES, BOOL):
            # One array for each integer of an element.
            rows = [self.leaves(t[1], x) for x in (v[1] if v else ())]
            return ["(" + " ".join(["arr", *column]) + ")" for column in
                    (zip(*rows) if rows else [()] * len(self.leaves(t[1], None)))]
        if t == "flat":
            return [l for i, u in enumerate(self.flat) for l in self.leaves(u, v and v[1][i])]
        return super().leaves(t, v)

    def zero(self, t):
        if t in RANGES or t == BOOL:
            return False if t == BOOL else 0
        if t[0] == "enum":
            return ("variant", t[1], 0, tuple(map(self.zero, self.enums[t[1]][0])))
        return ("tup", tuple(map(self.zero, self.fields(t))))

    def ev(self, e, env, out):
        if e[0] == "flat":
            return ("tup", tuple(self.ev(x, env, out) for x in e[1]))
        if e[0] == "idx" and e[3:] and e[3] != "of booleans":
            a, i = self.ev(e[1], env, out)[1], self.ev(e[2], env, out)
            if 0 <= i < len(a):
                return a[i]
            out.append(e)
            return self.zero(e[3])
        return super().ev(e, env, out)

    def inputs(self, f):
        _, params, ref, back, _, _ = f
        for _ in range(base.INPUTS):
            args = [(t, self.value(t)) for _, t in params]
            env = {x: v for (x, _), (_, v) in zip(params, args)}
            if ref:
                old = self.value(ref[2])
                args.append((ref[2], old))
                new = old if ref[1] is None else ("arr", ()) if ref[1] == [] else env[ref[1]]
                env |= {"old m": old, "final m": new, "result": env[back[0]]}
            yield args, env


base.Gen = Gen
if __name__ == "__main__":
    try:
        base.main()
    finally:
        print(dict(made))
