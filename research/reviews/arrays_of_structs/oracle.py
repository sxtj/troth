#!/usr/bin/env python3
"""Random Troth programs with arrays of structs, and an evaluator written from LANGUAGE_SPEC.md and the text format in SOURCE.md.
Not derived from crates/troth/src/gen.rs or interp.rs. Used by compare.py and claims.py."""
import random

INTS = {"i8": (-128, 127), "u8": (0, 255), "i64": (-2**63, 2**63 - 1), "u64": (0, 2**64 - 1), "i16": (-2**15, 2**15 - 1)}
BOOL, MATH = ("bool",), ("math",)
MAXLEN = 2**63 - 1


class V:  # a value of an enum
    def __init__(self, i, fs): self.i, self.fs = i, fs
    def __eq__(self, o): return isinstance(o, V) and (self.i, self.fs) == (o.i, o.fs)
    def __hash__(self): return hash((self.i, self.fs))
    def __repr__(self): return f"V({self.i},{self.fs})"


class Fault(Exception): pass
class Ret(Exception): pass
class Outside(Exception): pass
class TooLong(Exception): pass


def isint(t): return t[0] in ("int", "math")
def scalar(t): return t[0] in ("int", "bool")


class Var:
    def __init__(self, name, ty, mut, kind="local"): self.name, self.ty, self.mut, self.kind = name, ty, mut, kind


class Fn: pass


def tdiv(a, b):
    q = abs(a) // abs(b)
    return q if (a < 0) == (b < 0) else -q


def tmod(a, b): return a - b * tdiv(a, b)


class World:
    """Types, functions and how to print and evaluate them."""

    def __init__(self):
        self.structs, self.enums, self.fns, self.specs, self.consts = [], [], [], [], []
        # What a run came to: "enum elements", "literals", "parts", "several parts", "permutation", "permutation true".
        self.used = set()

    def comps(self, t):
        return [f[1] for f in self.structs[t[1]][1]] if t[0] == "struct" else list(t[1])

    def scalars(self, t):
        """How many integers and booleans, with those that say which variant an enum is, or None with an array inside."""
        if scalar(t): return 1
        if t[0] == "arr": return None
        if t[0] == "enum":
            vs = self.enums[t[1]][1]
            ns = [self.scalars(c) for _, ts in vs for c in ts]
            return None if None in ns else sum(ns) + len(vs) - 1
        ns = [self.scalars(c) for c in self.comps(t)]
        return None if None in ns else sum(ns)

    def enums_in(self, t):
        """Whether an element of this type has an enum in it."""
        return t[0] == "enum" or t[0] in ("struct", "tuple") and any(map(self.enums_in, self.comps(t)))

    def touch(self, t):
        if not scalar(t) and self.enums_in(t): self.used.add("enum elements")

    def ty(self, t):
        k = t[0]
        if k == "int": return t[1]
        if k == "bool": return "bool"
        if k == "struct": return self.structs[t[1]][0]
        if k == "enum": return self.enums[t[1]][0]
        if k == "arr": return f"[{self.ty(t[1])}]"
        return "(" + ", ".join(map(self.ty, t[1])) + ")"

    # Values as text

    def show(self, v, t):
        k = t[0]
        if isint(t): return str(v)
        if k == "bool": return "true" if v else "false"
        if k == "arr": return "[" + ", ".join(self.show(x, t[1]) for x in v) + "]"
        if k == "enum":
            name, vs = self.enums[t[1]]
            n, ts = vs[v.i]
            return f"{name}::{n}" + (("(" + ", ".join(self.show(x, y) for x, y in zip(v.fs, ts)) + ")") if ts else "")
        return "(" + ", ".join(self.show(x, y) for x, y in zip(v, self.comps(t))) + ")"

    def core(self, v, t):
        """The values of the core variables, in the format of `trothck run`. v is None for what isn't there."""
        k = t[0]
        if scalar(t): return [str(int(v or 0))]
        if k == "arr":
            if scalar(t[1]): return ["(arr" + "".join(f" {int(x)}" for x in v or []) + ")"]
            rows = [self.core(x, t[1]) for x in v or []]
            return ["(arr" + "".join(" " + r[c] for r in rows) + ")" for c in range(self.scalars(t[1]))]
        if k == "enum": return self.variants(v and (v.i, v.fs), self.enums[t[1]][1])
        cs = self.comps(t)
        return [x for i, c in enumerate(cs) for x in self.core(None if v is None else v[i], c)]

    def variants(self, v, vs):
        if len(vs) == 1: return [x for i, c in enumerate(vs[0][1]) for x in self.core(None if v is None else v[1][i], c)]
        h = len(vs) // 2
        right = v is not None and v[0] >= h
        return [str(int(right))] + self.variants(v if v and not right else None, vs[:h]) + \
            self.variants((v[0] - h, v[1]) if right else None, vs[h:])

    # Code

    def lit(self, v, t):
        """A literal for a value whose type is known from around it, as text. Not for arrays of structs."""
        k = t[0]
        if isint(t) or k == "bool": return self.show(v, t)
        if k == "struct":
            name, fs = self.structs[t[1]]
            return f"{name} {{ " + ", ".join(f"{f}: {self.lit(x, y)}" for x, (f, y) in zip(v, fs)) + " }"
        if k == "tuple": return "(" + ", ".join(self.lit(x, y) for x, y in zip(v, t[1])) + ")"
        raise ValueError(t)

    def zero(self, t):
        if isint(t): return 0
        if t[0] == "bool": return False
        if t[0] == "enum": return V(0, tuple(self.zero(c) for c in self.enums[t[1]][1][0][1]))
        return tuple(self.zero(c) for c in self.comps(t))

    def r(self, e, ctx=False):
        """An expression as text. ctx: the type is given from outside."""
        k, t = e[0], e[1]
        if k == "int":
            return str(e[2]) if ctx or t in (("int", "i64"), MATH) else f"({e[2]} as {t[1]})"
        if k == "bool": return "true" if e[2] else "false"
        if k == "var": return e[2].name
        if k == "const": return e[2]
        if k == "old": return f"old({e[2].name})"
        if k == "final": return f"final({e[2].name})"
        if k == "result": return "result"
        if k == "field":
            base = self.r(e[2])
            if e[2][0] in ("struct", "if", "match", "neg", "cast", "bin"): base = f"({base})"
            bt = e[2][1]
            return f"{base}.{self.structs[bt[1]][1][e[3]][0] if bt[0] == 'struct' else e[3]}"
        if k == "index":
            base = self.r(e[2])
            if e[2][0] in ("if", "match"): base = f"({base})"
            return f"{base}[{self.r(e[3])}]"
        if k == "len":
            base = self.r(e[2])
            if e[2][0] in ("if", "match"): base = f"({base})"
            return f"{base}.len()"
        if k == "bin": return f"({self.r(e[3], ctx)} {e[2]} {self.r(e[4], ctx)})"
        if k == "cmp": return f"({self.r(e[3])} {e[2]} {self.r(e[4])})"
        if k == "logic": return f"({self.r(e[3])} {e[2]} {self.r(e[4])})"
        if k == "not": return f"!{self.r(e[2])}" if e[2][0] == "var" else f"!({self.r(e[2])})"
        if k == "neg": return f"(-({self.r(e[2], ctx)}))"
        if k == "cast": return f"({self.r(e[2])} as {t[1]})"
        if k == "if": return f"if ({self.r(e[2])}) {self.block(e[3], ctx)} else {self.block(e[4], ctx)}"
        if k == "match":
            return f"match ({self.r(e[2])}) {{ " + " ".join(self.arm(a, e[2][1], ctx) for a in e[3]) + " }"
        if k == "struct":
            name, fs = self.structs[t[1]]
            return f"{name} {{ " + ", ".join(f"{fs[i][0]}: {self.r(x, True)}" for i, x in e[2]) + " }"
        if k == "tuple": return "(" + ", ".join(self.r(x, ctx) for x in e[2]) + ")"
        if k == "variant":
            name, vs = self.enums[t[1]]
            return f"{name}::{vs[e[2]][0]}" + ("(" + ", ".join(self.r(x, True) for x in e[3]) + ")" if e[3] else "")
        if k == "fill": return f"[{self.r(e[2], ctx)}; {self.r(e[3])}]"
        if k == "array": return "[" + ", ".join(self.r(x, ctx) for x in e[2]) + "]"
        if k == "call":
            return e[2].name + "(" + ", ".join("&mut " + self.place(a[1]) if a[0] == "ref" else self.r(a[1], True) for a in e[3]) + ")"
        if k == "scall": return e[2].name + "(" + ", ".join(self.r(a, True) for a in e[3]) + ")"
        if k == "perm": return f"permutation({self.r(e[2])}, {self.r(e[3])})"
        if k == "quant": return f"({e[2]} {e[3].name} in {self.r(e[4])}..{self.r(e[5])}: {self.r(e[6])})"
        raise ValueError(k)

    def arm(self, a, t, ctx):
        i, vs, body = a
        if i is None: pat = "_"
        else:
            name, all = self.enums[t[1]]
            pat = f"{name}::{all[i][0]}" + ("(" + ", ".join("_" if v is None else ("mut " if v.mut else "") + v.name for v in vs) + ")" if vs else "")
        return f"{pat} => {self.block(body, ctx)}"

    def block(self, b, ctx=False):
        out = [self.stmt(s) for s in b[0]]
        if b[1] is not None: out.append(self.r(b[1], ctx))
        return "{ " + "\n".join(out) + " }"

    def place(self, p):
        v, path, index, part = p
        s, t = v.name, v.ty
        for i in path: s, t = f"{s}.{self.structs[t[1]][1][i][0]}", self.comps(t)[i]
        if index is not None:
            s, t = f"{s}[{self.r(index)}]", t[1]
            for i in part: s, t = f"{s}.{self.structs[t[1]][1][i][0]}", self.comps(t)[i]
        return s

    def stmt(self, s):
        k = s[0]
        if k == "let": return f"let {'mut ' if s[1].mut else ''}{s[1].name}: {self.ty(s[1].ty)} = {self.r(s[2], True)};"
        if k == "lets": return "let (" + ", ".join(("mut " if v.mut else "") + v.name for v in s[1]) + f") = {self.r(s[2])};"
        if k == "assign": return f"{self.place(s[1])} = {self.r(s[2], True)};"
        if k == "expr": return f"{self.r(s[1])};"
        if k == "if": return f"if ({self.r(s[1])}) {self.block(s[2])}" + (f" else {self.block(s[3])}" if s[3] else "")
        if k == "matchs": return f"match ({self.r(s[1])}) {{ " + " ".join(self.arm(a, s[1][1], False) for a in s[2]) + " }"
        if k == "while":
            inv = f" invariant {{ {', '.join(map(self.r, s[2]))} }}" if s[2] else ""
            return f"while ({self.r(s[1])}){inv} decreases {self.r(s[3])} {self.block(s[4])}"
        if k == "assert": return f"assert {self.r(s[1])};"
        if k == "prove": return f"prove {self.r(s[1])};"
        if k == "return": return f"return {self.r(s[1], True)};"
        raise ValueError(k)

    def fn(self, f):
        ps = [f"{v.name}: &mut {self.ty(v.ty)}" if v.kind == "ref" else f"{'mut ' if v.mut else ''}{v.name}: {self.ty(v.ty)}" for v in f.params]
        s = f"fn {f.name}({', '.join(ps)}) -> {self.ty(f.ret)}"
        if f.req: s += f"\n  requires {{ {', '.join(map(self.r, f.req))} }}"
        if f.ens: s += f"\n  ensures {{ {', '.join(map(self.r, f.ens))} }}"
        return s + "\n" + self.block(f.body, True)

    def text(self, rng=None):
        out = [f"struct {n} {{ {', '.join(f'{f}: {self.ty(t)}' for f, t in fs)} }}" for n, fs in self.structs]
        out += ["enum " + n + " { " + ", ".join(v + ("(" + ", ".join(map(self.ty, ts)) + ")" if ts else "") for v, ts in vs) + " }" for n, vs in self.enums]
        out += [f"const {n}: {self.ty(t)} = {self.show(v, t)};" for n, t, v in self.consts]
        out += [f"spec fn {s.name}({', '.join(f'{v.name}: {self.ty(v.ty)}' for v in s.params)}) -> {self.ty(s.ret)} {{ {self.r(s.body, True)} }}" for s in self.specs]
        if rng: rng.shuffle(out)
        return "\n".join(out + [self.fn(f) for f in self.fns]) + "\n"

    # Evaluation of code

    def fit(self, n, t):
        lo, hi = INTS[t[1]]
        if not lo <= n <= hi: raise Fault("overflow")
        return n

    def call(self, f, args):
        """args in the order of the parameters. Returns the result and the final values of the `&mut` parameters."""
        self.depth += 1
        if self.depth > 30: raise TooLong
        env = {id(v): a for v, a in zip(f.params, args)}
        try: res = self.run(f.body, env)
        except Ret as r: res = r.args[0]
        self.depth -= 1
        return res, [env[id(v)] for v in f.params if v.kind == "ref"]

    def run(self, b, env):
        for s in b[0]: self.exec(s, env)
        return () if b[1] is None else self.ev(b[1], env)

    def get(self, p, env):
        v = env[id(p[0])]
        for i in p[1]: v = v[i]
        return v

    def put(self, v, path, new): return new if not path else v[:path[0]] + (self.put(v[path[0]], path[1:], new),) + v[path[0] + 1:]

    def set(self, p, env, new): env[id(p[0])] = self.put(env[id(p[0])], p[1], new)

    def at(self, p):
        """The type of the elements of the array at a place."""
        t = p[0].ty
        for i in p[1]: t = self.comps(t)[i]
        return t[1]

    def take(self, v, way):
        for i in way: v = v[i]
        return v

    def exec(self, s, env):
        self.steps += 1
        if self.steps > 20000: raise TooLong
        k = s[0]
        if k == "let": env[id(s[1])] = self.ev(s[2], env)
        elif k == "lets":
            for v, x in zip(s[1], self.ev(s[2], env)): env[id(v)] = x
        elif k == "assign":
            p = s[1]
            if p[2] is None: self.set(p, env, self.ev(s[2], env))
            else:
                i = self.ev(p[2], env)
                x = self.ev(s[2], env)
                a = self.get(p, env)
                if not 0 <= i < len(a): raise Fault("bounds")
                self.touch(self.at(p))
                self.set(p, env, a[:i] + [self.put(a[i], p[3], x)] + a[i + 1:])
        elif k == "expr": self.ev(s[1], env)
        elif k == "if":
            if self.ev(s[1], env): self.run(s[2], env)
            elif s[3]: self.run(s[3], env)
        elif k == "matchs": self.match(self.ev(s[1], env), s[2], env)
        elif k == "while":
            while self.ev(s[1], env):
                self.exec(("expr", ("bool", BOOL, True)), env)
                self.run(s[4], env)
        elif k == "assert":
            if not self.ev(s[1], env): raise Fault("assert")
        elif k == "return": raise Ret(self.ev(s[1], env))
        elif k != "prove": raise ValueError(k)

    def match(self, v, arms, env):
        for i, vs, body in arms:
            if i is None or i == v.i:
                for x, f in zip(vs, v.fs):
                    if x is not None: env[id(x)] = f
                return self.run(body, env)

    def ev(self, e, env):
        k, t = e[0], e[1]
        ev = lambda x: self.ev(x, env)
        if k in ("int", "bool"): return e[2]
        if k == "var": return env[id(e[2])]
        if k == "const": return e[3]
        if k == "field": return ev(e[2])[e[3]]
        if k == "index":
            a, i = ev(e[2]), ev(e[3])
            if not 0 <= i < len(a): raise Fault("bounds")
            self.touch(t)
            return a[i]
        if k == "len": return len(ev(e[2]))
        if k == "bin":
            a, b = ev(e[3]), ev(e[4])
            if e[2] in "/%":
                if b == 0: raise Fault("div-zero")
                q = self.fit(tdiv(a, b), t)
                return q if e[2] == "/" else self.fit(tmod(a, b), t)
            return self.fit({"+": a + b, "-": a - b, "*": a * b}[e[2]], t)
        if k == "cmp":
            a, b = ev(e[3]), ev(e[4])
            return {"==": a == b, "!=": a != b, "<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[e[2]]
        if k == "logic": return ev(e[3]) and ev(e[4]) if e[2] == "&&" else ev(e[3]) or ev(e[4])
        if k == "not": return not ev(e[2])
        if k == "neg": return self.fit(-ev(e[2]), t)
        if k == "cast": return self.fit(ev(e[2]), t)
        if k == "if": return self.run(e[3] if ev(e[2]) else e[4], env)
        if k == "match": return self.match(ev(e[2]), e[3], env)
        if k == "struct":
            fs = [(i, ev(x)) for i, x in e[2]]
            return tuple(x for _, x in sorted(fs, key=lambda f: f[0]))
        if k == "tuple": return tuple([ev(x) for x in e[2]])
        if k == "variant": return V(e[2], tuple([ev(x) for x in e[3]]))
        if k == "fill":
            x, n = ev(e[2]), ev(e[3])
            if not 0 <= n <= MAXLEN: raise Fault("overflow")
            if n > 500: raise TooLong
            return [x] * n
        if k == "array":
            if not scalar(t[1]): self.used.add("literals")
            return [ev(x) for x in e[2]]
        if k == "call":
            vals = []
            for a in e[3]:
                if a[0] == "val": vals.append(ev(a[1]))
                else: vals.append(None if a[1][2] is None else ev(a[1][2]))
            refs = [(j, a[1], vals[j]) for j, a in enumerate(e[3]) if a[0] == "ref"]
            for j, p, i in refs:
                if i is not None and not 0 <= i < len(self.get(p, env)): raise Fault("bounds")
            elems = [(id(p[0]), tuple(p[1]), i, tuple(p[3])) for _, p, i in refs if i is not None]
            for n, (v, path, i, way) in enumerate(elems):
                for u, qath, j, other in elems[:n]:
                    # The same element, or one is a part of the other. Different fields of one element are apart.
                    if (v, path, i) == (u, qath, j) and all(x == y for x, y in zip(way, other)): raise Fault("assert")
            for j, p, i in refs: vals[j] = self.get(p, env) if i is None else self.take(self.get(p, env)[i], p[3])
            res, finals = self.call(e[2], vals)
            rows = [p for _, p, i in refs if i is not None and not scalar(self.at(p))]
            if rows: self.used.add("parts")
            if len(rows) > 1: self.used.add("several parts")
            for p in rows: self.touch(self.at(p))
            for (j, p, i), new in zip(refs, finals):
                if i is None: self.set(p, env, new)
                else:
                    a = self.get(p, env)
                    self.set(p, env, a[:i] + [self.put(a[i], p[3], new)] + a[i + 1:])
            return res
        raise ValueError(k)

    # Evaluation of specifications. `strict` raises Outside for an index that is looked at and out of bounds.

    def sp(self, e, env, strict):
        k = e[0]
        sp = lambda x: self.sp(x, env, strict)
        self.steps += 1
        if self.steps > 200000: raise TooLong
        if k in ("int", "bool"): return e[2]
        if k == "const": return e[3]
        if k == "var": return env[id(e[2])]
        if k == "old": return env["old", id(e[2])]
        if k == "final": return env["final", id(e[2])]
        if k == "result": return env["result"]
        if k == "field": return sp(e[2])[e[3]]
        if k == "index":
            a, i = sp(e[2]), sp(e[3])
            if 0 <= i < len(a): return a[i]
            if strict: raise Outside
            return self.zero(e[1])
        if k == "len": return len(sp(e[2]))
        if k == "bin":
            a, b = sp(e[3]), sp(e[4])
            return {"+": lambda: a + b, "-": lambda: a - b, "*": lambda: a * b, "/": lambda: tdiv(a, b), "%": lambda: tmod(a, b)}[e[2]]()
        if k == "cmp":
            a, b = sp(e[3]), sp(e[4])
            if e[2] in ("==", "!="): return (a == b) == (e[2] == "==")
            return {"<": a < b, "<=": a <= b, ">": a > b, ">=": a >= b}[e[2]]
        if k == "logic":
            a = sp(e[3])
            if e[2] == "&&": return a and sp(e[4])
            if e[2] == "||": return a or sp(e[4])
            return not a or sp(e[4])
        if k == "not": return not sp(e[2])
        if k == "neg": return -sp(e[2])
        if k == "if": return sp(e[3][1] if sp(e[2]) else e[4][1])
        if k == "match":
            v = sp(e[2])
            for i, vs, body in e[3]:
                if i is None or i == v.i:
                    inner = dict(env)
                    for x, f in zip(vs, v.fs):
                        if x is not None: inner[id(x)] = f
                    return self.sp(body[1], inner, strict)
        if k == "struct": return tuple(x for _, x in sorted([(i, sp(x)) for i, x in e[2]], key=lambda f: f[0]))
        if k == "tuple": return tuple([sp(x) for x in e[2]])
        if k == "variant": return V(e[2], tuple([sp(x) for x in e[3]]))
        if k == "scall": return self.sp(e[2].body, {id(v): sp(a) for v, a in zip(e[2].params, e[3])}, strict)
        if k == "perm":
            a, b = sp(e[2]), list(sp(e[3]))
            same = len(a) == len(b)
            for x in a:
                if x in b: b.remove(x)
                else: same = False
            if not scalar(e[2][1][1]): self.used |= {"permutation"} | ({"permutation true"} if same and a else set())
            return same
        if k == "quant":
            lo, hi = sp(e[4]), sp(e[5])
            if hi - lo > 60: raise TooLong
            all_ = [self.sp(e[6], {**env, id(e[3]): i}, strict) for i in range(lo, hi)]
            return all(all_) if e[2] == "forall" else any(all_)
        raise ValueError(k)

    def holds(self, cs, env, strict):
        out = True
        for c in cs:
            try: out = self.sp(c, env, strict) and out
            except Outside: out = False
        return out

    def outcome(self, f, args):
        """('done', result, finals, requires, ensures) or ('fault', kind, requires)."""
        self.steps, self.depth, self.used = 0, 0, set()
        entry = {id(v): a for v, a in zip(f.params, args)}
        req = self.holds(f.req, entry, False)
        self.steps = 0
        try: res, finals = self.call(f, args)
        except Fault as x: return ("fault", x.args[0], req)
        env = dict(entry)
        env["result"] = res
        for v, a in zip(f.params, args): env["old", id(v)] = a
        for v, a in zip([v for v in f.params if v.kind == "ref"], finals): env["final", id(v)] = a
        self.steps = 0
        return ("done", res, finals, req, self.holds(f.ens, env, True))


class Gen:
    def __init__(self, seed, contracts=True, provable=False):
        self.g = random.Random(seed)
        self.w, self.n, self.contracts, self.provable = World(), 0, contracts, provable
        self.scope, self.nocall, self.inloop, self.inner, self.fn, self.want_perm = [], False, 0, 0, None, False
        self.types()
        if self.contracts: self.spec_fns()

    def chance(self, p): return self.g.random() * 100 < p
    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    # Types

    def int_ty(self): return ("int", self.g.choice(["i64", "i64", "u64", "u8", "i8", "i16"]))
    def scalar_ty(self): return BOOL if self.chance(25) else self.int_ty()

    def flats(self):
        """Structs and enums without arrays."""
        ts = [("struct", i) for i in range(len(self.w.structs))] + [("enum", i) for i in range(len(self.w.enums))]
        return [t for t in ts if self.w.scalars(t) is not None]

    def flat_ty(self, depth=1):
        flats = self.flats()
        if depth and flats and self.chance(40): return self.g.choice(flats)
        if depth and self.chance(12): return ("tuple", tuple(self.flat_ty(0) for _ in range(self.g.randint(2, 3))))
        return self.scalar_ty()

    def row_ty(self):
        flats = [t for t in self.flats() if self.w.scalars(t)]
        if flats and self.chance(80): return self.g.choice(flats)
        for _ in range(9):
            t = ("tuple", tuple(self.flat_ty(1) for _ in range(self.g.randint(2, 3))))
            if self.w.scalars(t): return t
        return ("tuple", (BOOL, ("int", "u8")))

    def any_ty(self, enums=True):
        r = self.g.random()
        if r < .25: return self.scalar_ty()
        if r < .55: return ("arr", self.row_ty())
        if r < .62: return ("arr", self.scalar_ty())
        if r < .70 and enums and self.w.enums: return ("enum", self.g.randrange(len(self.w.enums)))
        if r < .92 and self.w.structs: return ("struct", self.g.randrange(len(self.w.structs)))
        return ("tuple", tuple(self.any_ty(False) for _ in range(2)))

    def types(self):
        w = self.w
        flat = lambda n: w.enums.append((self.name("E"), [(self.name("V"), [self.flat_ty() for _ in range(self.g.choice([0, 1, 1, 2]))]) for _ in range(n)]))
        if self.chance(50): w.structs.append((self.name("N"), []))
        if self.chance(80): flat(self.g.choice([1, 2, 2, 3, 3, 4]))
        for _ in range(self.g.randint(2, 3)):
            w.structs.append((self.name("P"), [(self.name("p"), self.flat_ty()) for _ in range(self.g.randint(1, 4))]))
        if self.chance(50): flat(self.g.randint(2, 3))
        self.small()
        for _ in range(self.g.randint(0, 1)):
            w.enums.append((self.name("E"), [(self.name("V"), [self.any_ty(False) for _ in range(self.g.randint(0, 2))]) for _ in range(self.g.randint(1, 4))]))
        for _ in range(self.g.randint(1, 2)):
            w.structs.append((self.name("S"), [(self.name("s"), self.any_ty()) for _ in range(self.g.randint(1, 3))]))
        w.enums.append((self.name("E"), [(self.name("V"), [self.any_ty(False) for _ in range(self.g.randint(0, 2))]) for _ in range(self.g.randint(2, 4))]))
        for _ in range(self.g.randint(0, 2)):
            t = self.scalar_ty()
            w.consts.append((self.name("C"), t, self.value(t)))

    def small(self): pass

    def rows(self, t):
        """Whether there is an array of structs in a value."""
        if t[0] == "arr": return not scalar(t[1])
        if t[0] == "enum": return any(self.rows(c) for v in self.w.enums[t[1]][1] for c in v[1])
        return not scalar(t) and any(self.rows(c) for c in self.w.comps(t))

    # Values

    def value(self, t):
        k = t[0]
        if k == "int":
            lo, hi = INTS[t[1]]
            r = self.g.random()
            n = self.g.randint(0, 2) if r < .85 else self.g.randint(-9, 9) if r < .97 else self.g.choice([lo + 1, hi, hi - 1])
            return max(lo, min(2**63 - 1, hi, n))
        if k == "bool": return self.chance(50)
        if k == "arr": return [self.value(t[1]) for _ in range(self.g.choice([0, 1, 2] + [3] * 22 + [4]))]
        if k == "enum":
            i = self.g.randrange(len(self.w.enums[t[1]][1]))
            return V(i, tuple(self.value(c) for c in self.w.enums[t[1]][1][i][1]))
        return tuple(self.value(c) for c in self.w.comps(t))

    # Code

    def visible(self):
        seen, out = set(), []
        for v in reversed(self.scope):
            if v.name not in seen: out.append(v)
            seen.add(v.name)
        return out

    def paths(self, want, spec=None, rows=True):
        """Expressions without effects that read something of type `want`: variables, fields, elements."""
        out = []
        eq = (lambda t: isint(t)) if want == MATH else (lambda t: t == want)

        def go(e, depth):
            t = e[1]
            if eq(t): out.append(e)
            if depth > 4: return
            if t[0] in ("struct", "tuple"):
                for i, c in enumerate(self.w.comps(t)): go(("field", c, e, i), depth + 1)
            if t[0] == "arr" and rows and (eq(t[1]) or not scalar(t[1])):
                go(("index", t[1], e, None), depth + 1)
        for e in spec if spec is not None else [("var", v.ty, v) for v in self.visible()]: go(e, 0)
        return out

    def small_index(self, a=None, spec=False):
        r = self.g.random()
        if r < .9: return ("int", MATH if spec else ("int", self.g.choice(["i64", "u8", "u64"])), self.g.choice([0, 1, 2]) if self.chance(99) else 3)
        ty = MATH if spec else self.int_ty()
        return self.sexpr(MATH, 1) if spec else self.expr(ty, 1)

    def fill_index(self, e, spec=False):
        """Puts indices where `paths` left them open."""
        if e[0] == "index": return ("index", e[1], self.fill_index(e[2], spec), self.small_index(None, spec) if e[3] is None else e[3])
        if e[0] == "field": return ("field", e[1], self.fill_index(e[2], spec), e[3])
        return e

    def expr(self, t, d):
        k = t[0]
        ps = self.paths(t)
        if ps and self.chance(60 if d > 0 else 85):
            rows = [p for p in ps if "index" in (p[0], p[2][0] if p[0] == "field" else "")]
            return self.fill_index(self.g.choice(rows if rows and self.chance(60) else ps))
        if d <= 0: return self.leaf(t, d)
        r = self.g.random()
        if r < .12: return ("if", t, self.expr(BOOL, d - 1), self.vblock(t, d - 1), self.vblock(t, d - 1))
        if r < .18 and self.w.enums:
            e = self.enum()
            return ("match", t, self.expr(e, d - 1), self.arms(e, lambda: self.vblock(t, d - 1)))
        if r < .32 and not self.nocall:
            c = self.call(t, d - 1)
            if c: return c
        if r < .38:  # a component of something that is made here
            other = [self.flat_ty() for _ in range(self.g.randint(1, 2))]
            i = self.g.randint(0, len(other))
            ts = tuple(other[:i] + [t] + other[i:])
            return ("field", t, ("tuple", ("tuple", ts), [self.expr(c, d - 1) for c in ts]), i)
        if r < .42 and self.w.scalars(t): return ("index", t, self.expr(("arr", t), d - 1), self.small_index())
        return self.leaf(t, d)

    def leaf(self, t, d):
        k = t[0]
        if k == "int":
            if d > 0 and self.chance(55):
                r = self.g.random()
                if r < .5: return ("bin", t, self.g.choice("++++++-*/%"), self.expr(t, d - 1), self.expr(t, d - 1))
                if r < .6 and t[1][0] == "i": return ("neg", t, self.expr(t, d - 1))
                if r < .8: return ("cast", t, self.expr(self.int_ty(), d - 1))
                if t[1] == "u64": return ("len", t, self.expr(("arr", self.row_ty() if self.chance(80) else self.scalar_ty()), d - 1))
            cs = [c for c in self.w.consts if c[1] == t]
            if cs and self.chance(20):
                c = self.g.choice(cs)
                return ("const", t, c[0], c[2])
            return ("int", t, self.value(t))
        if k == "bool":
            if d > 0 and self.chance(75):
                r = self.g.random()
                if r < .5:
                    it = self.int_ty()
                    return ("cmp", t, self.g.choice(["==", "!=", "<", "<=", ">", ">="]), self.expr(it, d - 1), self.expr(it, d - 1))
                if r < .58: return ("cmp", t, self.g.choice(["==", "!="]), self.expr(BOOL, d - 1), self.expr(BOOL, d - 1))
                if r < .7: return ("not", t, self.expr(BOOL, d - 1))
                a = self.expr(BOOL, d - 1)
                old, self.nocall = self.nocall, True
                b = self.expr(BOOL, d - 1)
                self.nocall = old
                return ("logic", t, self.g.choice(["&&", "||"]), a, b)
            return ("bool", t, self.chance(50))
        if k == "arr":
            if self.chance(50 if scalar(t[1]) else 35): return ("array", t, [self.expr(t[1], d - 1) for _ in range(self.g.randint(1, 3))])
            n = ("int", ("int", self.g.choice(["i64", "u8", "i8"])), self.g.choice([1, 2, 0] + [3] * 27 + [4, 5] if self.chance(99) else [-1]))
            if d > 0 and self.chance(3): n = self.expr(self.int_ty(), 1)
            return ("fill", t, self.expr(t[1], d - 1), n)
        if k == "struct":
            fs = [(i, c) for i, c in enumerate(self.w.comps(t))]
            if self.chance(50): self.g.shuffle(fs)
            return ("struct", t, [(i, self.expr(c, d - 1)) for i, c in fs])
        if k == "tuple": return ("tuple", t, [self.expr(c, d - 1) for c in t[1]])
        i = self.g.randrange(len(self.w.enums[t[1]][1]))
        return ("variant", t, i, [self.expr(c, d - 1) for c in self.w.enums[t[1]][1][i][1]])

    def new(self, ty, mut=None):
        params = {v.name for v in self.fn.params} if self.fn else set()
        old = [v.name for v in self.visible() if v.name not in params and v.kind == "local"]
        name = self.g.choice(old) if old and self.chance(20) else self.name("x")
        return Var(name, ty, self.chance(75) if mut is None else mut)

    def arms(self, e, body):
        vs = self.w.enums[e[1]][1]
        order = list(range(len(vs)))
        self.g.shuffle(order)
        cut = self.g.randint(1, len(vs)) if self.chance(40) else len(vs)
        out = []
        for i in order[:cut] + ([None] if cut < len(vs) else []):
            mark = len(self.scope)
            xs, names = [], set()
            for t in vs[i][1] if i is not None else []:
                if self.chance(15): xs.append(None)
                else:
                    v = Var(self.name("m"), t, self.chance(50))
                    xs.append(v)
                    self.scope.append(v)
            out.append((i, xs, body()))
            del self.scope[mark:]
        return out

    def enum(self):
        es = [("enum", i) for i in range(len(self.w.enums))]
        if self.provable: es = [e for e in es if not self.rows(e)] or es
        return self.g.choice(es)

    def vblock(self, t, d):
        mark = len(self.scope)
        self.inner += 1
        ss = [self.stmt(d - 1) for _ in range(self.g.choice([0, 0, 0, 1, 1, 2]))]
        self.inner -= 1
        out = (ss, self.expr(t, d - 1))
        del self.scope[mark:]
        return out

    def ublock(self, d, ret=False):
        mark = len(self.scope)
        self.inner += 1
        ss = [self.stmt(d - 1) for _ in range(self.g.randint(1, 2))]
        self.inner -= 1
        if ret: ss.append(("return", self.expr(self.fn.ret, 1)))
        del self.scope[mark:]
        return (ss, None)

    def places(self, ok, elements=True):
        """Places that can be assigned. Indices are None in the third part of an element, and True marks them."""
        out = []

        def go(v, path, t):
            if ok(t): out.append((v, path, None, (), t, False))
            if t[0] == "struct":
                for i, c in enumerate(self.w.comps(t)): go(v, path + (i,), c)
            if t[0] == "arr" and elements: part(v, path, t[1], ())

        def part(v, path, t, way):
            if ok(t) and self.w.scalars(t): out.append((v, path, None, way, t, True))
            if t[0] == "struct":
                for i, c in enumerate(self.w.comps(t)): part(v, path, c, way + (i,))
        for v in self.visible():
            if v.mut and v.kind != "counter": go(v, (), v.ty)
        return out

    def call(self, t, d):
        fs = [f for f in self.w.fns if f.ret == t and not f.wrapper]
        if not fs: return None
        f = self.g.choice(fs)
        args, used, elems = [], [], []
        for v in f.params:
            if v.kind != "ref":
                args.append(("val", self.expr(v.ty, d)))
                continue
            ps = []
            for p in self.places(lambda t: t == v.ty):
                # Two elements of one array are up to their indices.
                if not any(q[0] is p[0] and not (p[5] and q[5]) and all(a == b for a, b in zip(q[1], p[1])) for q in used): ps.append(p)
            if not ps: return None
            p = self.g.choice(ps)
            index = None
            if p[5]:
                index = self.small_index()
                index = self.apart(index, [q[3] for q in used if q[5] and q[0] is p[0] and q[1] == p[1]], p[3])
            used.append(p)
            args.append(("ref", (p[0], p[1], index, p[3])))
        return ("call", t, f, args)

    def apart(self, index, ways, way):
        """The same literal twice is an error, unless the parts are different ones."""
        if index[0] == "int" and any(all(a == b for a, b in zip(way, w)) for w in ways): return ("bin", index[1], "+", index, ("int", index[1], 0))
        return index

    def swapper(self, t):
        for f in self.w.fns:
            if f.name.startswith("sw") and f.params[0].ty == t: return f
        f = Fn()
        p, q, x = Var("p", t, True, "ref"), Var("q", t, True, "ref"), Var("x", t, False)
        eq = lambda a, b: ("cmp", BOOL, "==", ("final", t, a), ("old", t, b))
        f.name, f.params, f.ret, f.req, f.ens, f.wrapper = self.name("sw"), [p, q], BOOL, [], [eq(p, q), eq(q, p)], False
        f.body = ([("let", x, ("var", t, p)), ("assign", (p, (), None, ()), ("var", t, q)), ("assign", (q, (), None, ()), ("var", t, x))], ("bool", BOOL, True))
        self.w.fns.append(f)
        return f

    def swap(self):
        """Exchanges two elements or parts of them, by a call or by hand. Now and then something goes wrong on the way."""
        ps = [p for p in self.places(lambda t: True) if p[5]]
        ps = [p for p in ps if not scalar(self.w.at(p))] or ps
        if not ps: return None
        p = self.g.choice([p for p in ps if not p[3]] if self.chance(65) else ps)
        others = [q for q in ps if q[4] == p[4] and q[0] is p[0] and q[1] == p[1]]
        q = p if self.chance(80) else self.g.choice(others)
        i, j = self.small_index(), self.small_index()
        t = p[4]
        if self.chance(50) and not self.nocall:
            return ("expr", ("call", BOOL, self.swapper(t), [("ref", (p[0], p[1], i, p[3])), ("ref", (q[0], q[1], self.apart(j, [p[3]], q[3]), q[3]))]))
        x = Var(self.name("t"), t, False)

        def read(p, i):
            e, t = ("var", p[0].ty, p[0]), p[0].ty
            for c in p[1]: t = self.w.comps(t)[c]; e = ("field", t, e, c)
            t = t[1]
            e = ("index", t, e, i)
            for c in p[3]: t = self.w.comps(t)[c]; e = ("field", t, e, c)
            return e
        k = i if self.chance(92) else self.small_index()
        ss = [("let", x, read(p, i)), ("assign", (p[0], p[1], i, p[3]), read(q, j)), ("assign", (q[0], q[1], j, q[3]), ("var", t, x) if self.chance(92) else read(p, k))]
        return ("if", ("bool", BOOL, True), (ss, None), None)

    def stmt(self, d):
        if self.chance(9):
            s = self.swap()
            if s: return s
        r = self.g.random()
        ps = self.places(lambda t: True)
        rows = [p for p in ps if p[5] and not (scalar(p[4]) and not p[3])]
        if r < .30 and rows: ps = rows
        if r < .55 and ps:
            p = self.g.choice(ps)
            index = self.small_index() if p[5] else None
            return ("assign", (p[0], p[1], index, p[3]), self.expr(p[4], d))
        if r < .66 and d > 0: return ("if", self.expr(BOOL, d - 1), self.ublock(d - 1, self.chance(12)), self.ublock(d - 1) if self.chance(50) else None)
        if r < .70 and d > 0 and self.inloop < 2: return self.loop(d - 1)
        if r < .74 and d > 0:
            e = self.enum()
            return ("matchs", self.expr(e, d - 1), self.arms(e, lambda: self.ublock(d - 1)))
        if r < .76: return ("assert", ("logic", BOOL, "||", self.expr(BOOL, 1), ("bool", BOOL, self.chance(96))))
        if r < .80 and not self.nocall:
            fs = [f for f in self.w.fns if not f.wrapper]
            if fs:
                c = self.call(self.g.choice(fs).ret, 1)
                if c: return ("expr", c)
        if r < .84 and not self.provable:
            t = ("tuple", (self.any_ty(), self.any_ty(), self.scalar_ty())[:self.g.randint(2, 3)])
            e = self.expr(t, d)
            vs = [Var(self.name("x"), c, self.chance(70)) for c in t[1]]
            if e[0] == "tuple": e = ("call", t, self.identity(t), [("val", e)]) if not self.nocall else ("if", t, ("bool", BOOL, True), ([], e), ([], e))
            if "if" == e[0]: return ("assert", ("bool", BOOL, True))
            self.scope += vs
            return ("lets", vs, e)
        t = self.any_ty()
        while self.provable and self.inner and self.rows(t): t = self.any_ty()
        e = self.expr(t, d)
        v = self.new(t)
        self.scope.append(v)
        return ("let", v, e)

    def identity(self, t):
        for f in self.w.fns:
            if f.name.startswith("id") and f.ret == t: return f
        f = Fn()
        v = Var("v", t, False, "param")
        f.name, f.params, f.ret, f.req, f.ens, f.body, f.wrapper = self.name("id"), [v], t, [], [], ([], ("var", t, v)), False
        self.w.fns.append(f)
        return f

    def cond(self, d):
        """For a loop: only what LANGUAGE_SPEC allows there."""
        def num(t, d):
            ps = self.paths(t)
            if ps and self.chance(80): return self.plain_index(self.g.choice(ps))
            if d and self.chance(40): return ("bin", t, self.g.choice("+-"), num(t, d - 1), num(t, d - 1))
            return ("int", t, self.value(t))
        r = self.g.random()
        if d and r < .3: return ("logic", BOOL, self.g.choice(["&&", "||"]), self.cond(d - 1), self.cond(d - 1))
        if d and r < .4: return ("not", BOOL, self.cond(d - 1))
        ps = self.paths(BOOL)
        if ps and r < .7: return self.plain_index(self.g.choice(ps))
        t = self.int_ty()
        return ("cmp", BOOL, self.g.choice(["==", "!=", "<", ">="]), num(t, 1), num(t, 1))

    def plain_index(self, e):
        if e[0] == "index":
            ks = [v for v in self.visible() if v.kind == "counter"]
            i = ("var", ks[0].ty, ks[0]) if ks and self.chance(60) else ("int", ("int", "i64"), self.g.randint(0, 1))
            return ("index", e[1], self.plain_index(e[2]), i)
        if e[0] == "field": return ("field", e[1], self.plain_index(e[2]), e[3])
        return e

    def loop(self, d):
        t = ("int", self.g.choice(["u64", "u8", "i64"]))
        k = Var(self.name("k"), t, True, "counter")
        n = self.g.randint(1, 3)
        mark = len(self.scope)
        self.scope.append(k)
        self.inloop += 1
        less = ("cmp", BOOL, "<", ("var", t, k), ("int", t, n))
        c = ("logic", BOOL, "&&", less, self.cond(1)) if self.chance(45) else less
        old, self.nocall = self.nocall, self.nocall
        body = self.ublock(d)
        inv = [self.claim(self.here())] if self.contracts and self.chance(40) else []
        self.nocall = old
        self.inloop -= 1
        del self.scope[mark:]
        body[0].append(("assign", (k, (), None, ()), ("bin", t, "+", ("var", t, k), ("int", t, 1))))
        w = ("while", c, inv, ("bin", MATH, "-", ("int", MATH, n), ("var", MATH, k)), body)
        return ("if", ("bool", BOOL, True), ([("let", k, ("int", t, 0)), w], None), None)

    def here(self):
        """What a specification in the body can name."""
        return [("var", v.ty, v) for v in self.visible()] + [("old", v.ty, v) for v in self.fn.params if v.mut and v.kind != "counter"]

    # Specifications. `self.sv` are the expressions that name something.

    def spec_fns(self):
        for _ in range(self.g.randint(1, 3)):
            f = Fn()
            f.name = self.name("spec")
            f.params = [Var(self.name("q"), t, False) for t in [("arr", self.row_ty()) if self.chance(60) else self.any_ty() for _ in range(self.g.randint(1, 2))]]
            f.ret = self.g.choice([BOOL, BOOL, ("int", "i64"), self.row_ty()])
            self.sv = [("var", v.ty, v) for v in f.params]
            f.body = self.sexpr(f.ret, 2)
            self.w.specs.append(f)

    def claim(self, names, d=2):
        self.sv = names
        return self.sexpr(BOOL, d)

    def sexpr(self, t, d):
        k = t[0]
        ps = self.paths(MATH if isint(t) else t, self.sv)
        if ps and self.chance(35 if d > 0 and k == "bool" else 70):
            rows = [p for p in ps if "index" in (p[0], p[2][0] if p[0] == "field" else "")]
            return self.sindex(self.g.choice(rows if rows and self.chance(60) else ps))
        if d > 0:
            r = self.g.random()
            if r < .08: return ("if", t, self.sexpr(BOOL, d - 1), ([], self.sexpr(t, d - 1)), ([], self.sexpr(t, d - 1)))
            if r < .16:
                es = [p for i in range(len(self.w.enums)) for p in self.paths(("enum", i), self.sv)]
                if es:
                    e = self.sindex(self.g.choice(es))
                    return ("match", t, e, self.sarms(e[1], t, d - 1))
            if r < .24 and not self.provable or r < .1:
                fs = [f for f in self.w.specs if f.ret == t]
                if fs:
                    f = self.g.choice(fs)
                    return ("scall", t, f, [self.sexpr(v.ty, d - 1) for v in f.params])
        if isint(t):
            if d > 0 and self.chance(50):
                r = self.g.random()
                if r < .45: return ("bin", MATH, self.g.choice("+-*"), self.sexpr(MATH, d - 1), self.sexpr(MATH, d - 1))
                if r < .6: return ("bin", MATH, self.g.choice("/%"), self.sexpr(MATH, d - 1), ("int", MATH, self.g.randint(1, 4)))
                if r < .7: return ("neg", MATH, self.sexpr(MATH, d - 1))
                a = self.arrays()
                if a: return ("len", MATH, self.g.choice(a))
            return ("int", MATH, self.g.randint(0, 3))
        if k == "bool":
            if d <= 0: return ("bool", t, self.chance(50))
            r = self.g.random()
            if r < .10 or self.want_perm:
                a = [p for p in self.arrays() if not scalar(p[1][1])] or self.arrays()
                if a:
                    pairs = [(p, q) for p in a for q in a if p != q and p[1] == q[1]]
                    if pairs and self.chance(85): return ("perm", t, *map(self.sindex, self.g.choice(pairs)))
                    a = self.g.choice(a)
                    return ("perm", t, a, self.sexpr(a[1], d - 1))
            if r < .27: return ("cmp", t, self.g.choice(["==", "!=", "<", "<=", ">", ">="]), self.sexpr(MATH, d - 1), self.sexpr(MATH, d - 1))
            if r < .5:  # whole values
                es = [p for ty in {q[1] for q in self.sv} | set(self.flats()) | {("struct", i) for i in range(len(self.w.structs))} | {q[1][1] for q in self.arrays()} if not isint(ty) for p in self.paths(ty, self.sv)]
                if es:
                    e = self.g.choice(es)
                    return ("cmp", t, self.g.choice(["==", "==", "!="]), self.sindex(e), self.sexpr(e[1], d - 1))
            if r < .72:
                a = self.arrays()
                q = Var(self.name("z"), MATH, False)
                lo = ("int", MATH, 0) if self.chance(80) else ("int", MATH, self.g.randint(-1, 2))
                hi = ("len", MATH, self.g.choice(a)) if a and self.chance(80) else ("int", MATH, self.g.randint(0, 3))
                self.sv = self.sv + [("var", MATH, q)]
                body = self.sexpr(BOOL, d - 1)
                self.sv = self.sv[:-1]
                return ("quant", t, self.g.choice(["forall", "forall", "exists"]), q, lo, hi, body)
            if r < .8: return ("not", t, self.sexpr(BOOL, d - 1))
            return ("logic", t, self.g.choice(["&&", "||", "==>"]), self.sexpr(BOOL, d - 1), self.sexpr(BOOL, d - 1))
        if k == "struct":
            fs = list(enumerate(self.w.comps(t)))
            if self.chance(50): self.g.shuffle(fs)
            if all(self.can(c) for _, c in fs): return ("struct", t, [(i, self.sexpr(c, d - 1)) for i, c in fs])
        if k == "tuple" and all(self.can(c) for c in t[1]): return ("tuple", t, [self.sexpr(c, d - 1) for c in t[1]])
        if k == "enum":
            vs = [i for i, v in enumerate(self.w.enums[t[1]][1]) if all(self.can(c) for c in v[1])]
            if vs:
                i = self.g.choice(vs)
                return ("variant", t, i, [self.sexpr(c, d - 1) for c in self.w.enums[t[1]][1][i][1]])
        if not ps: raise Retry
        return self.sindex(self.g.choice(ps))

    def can(self, t):
        if scalar(t): return True
        if self.paths(t, self.sv): return True
        if t[0] == "arr": return False
        if t[0] == "enum": return any(all(self.can(c) for c in v[1]) for v in self.w.enums[t[1]][1])
        return all(self.can(c) for c in self.w.comps(t))

    def arrays(self):
        ts = set()

        def go(t):
            if t[0] == "arr": ts.add(t)
            elif t[0] in ("struct", "tuple"): [go(c) for c in self.w.comps(t)]
        for e in self.sv: go(e[1])
        return [p for t in sorted(ts) for p in self.paths(t, self.sv)]

    def sindex(self, e):
        if e[0] == "index":
            qs = [q for q in self.sv if q[1] == MATH]
            r = self.g.random()
            i = self.g.choice(qs) if qs and r < .7 else ("int", MATH, self.g.randint(0, 2)) if r < .93 else self.sexpr(MATH, 1)
            return ("index", e[1], self.sindex(e[2]), i)
        if e[0] == "field": return ("field", e[1], self.sindex(e[2]), e[3])
        return e

    def sarms(self, e, t, d):
        vs = self.w.enums[e[1]][1]
        out = []
        keep, last = self.sv, self.chance(40)
        for i in range(len(vs)):
            if last and i == len(vs) - 1 and len(vs) > 1: i = None
            xs = [None if self.chance(15) else Var(self.name("m"), c, False) for c in (vs[i][1] if i is not None else [])]
            self.sv = keep + [("var", x.ty, x) for x in xs if x]
            out.append((i, xs, ([], self.sexpr(t, d))))
        self.sv = keep
        return out

    # Functions

    def function(self, params=True):
        f = Fn()
        f.name, f.wrapper, f.req, f.ens = self.name("f"), False, [], []
        f.params = []
        if params:
            for _ in range(self.g.randint(1, 3)):
                t = ("arr", self.row_ty()) if self.chance(45) else self.any_ty()
                ref = self.chance(35)
                if ref and self.chance(45): t = self.flat_ty()
                # Two arrays of one type, so that there is something to compare.
                if f.params and f.params[-1].ty[0] == "arr" and self.chance(35): t = f.params[-1].ty
                f.params.append(Var(self.name("a"), t, ref or self.chance(40), "ref" if ref else "param"))
        f.ret = self.any_ty()
        self.fn, self.scope, self.inloop = f, list(f.params), 0
        ss = [self.stmt(2) for _ in range(self.g.randint(2, 6) if not self.provable else self.g.randint(1, 4))]
        if self.contracts and self.chance(50): ss.insert(self.g.randint(0, len(ss)) if not self.scope else len(ss), ("prove", self.claim(self.here())))
        f.body = (ss, self.expr(f.ret, 2))
        if self.contracts:
            f.req = [self.claim([("var", v.ty, v) for v in f.params], 1) for _ in range(self.g.randint(0, 1) if f.params else 0)]
            f.ens = [self.claim(self.after(f)) for _ in range(self.g.randint(1, 2))]
            if self.chance(30):
                self.want_perm = True
                f.ens.append(self.claim(self.after(f), 1))
                self.want_perm = False
        return f

    def args(self, f):
        """Values for the parameters. Often an array has the elements of the one before in another order, or nearly."""
        out = []
        for v in f.params:
            a = self.value(v.ty)
            if out and v.ty[0] == "arr" and f.params[len(out) - 1].ty == v.ty and self.chance(75): a = self.near(out[-1], v.ty[1])
            out.append(a)
        return out

    def near(self, a, t):
        a = list(a)
        self.g.shuffle(a)
        r = self.g.random()
        if r < .5 or not a: return a
        if r < .75 and t[0] in ("struct", "tuple") and self.w.comps(t):
            # One field is in an order of its own, so each field alone is a rearrangement.
            c = self.g.randrange(len(self.w.comps(t)))
            col = [x[c] for x in a]
            self.g.shuffle(col)
            return [x[:c] + (y,) + x[c + 1:] for x, y in zip(a, col)]
        i, j = self.g.randrange(len(a)), self.g.randrange(len(a))
        if r < .9: a[i] = a[j]  # the same elements, not equally often
        else: a[i] = self.value(t)
        return a

    def after(self, f):
        out = [("result", f.ret)]
        for v in f.params:
            if v.kind == "ref": out += [("old", v.ty, v), ("final", v.ty, v)]
            else: out.append(("old" if v.mut else "var", v.ty, v))
        return out

    def build(self, v, t, pre):
        """An expression with this value. Some arrays of structs are made by statements, which go to `pre`."""
        k = t[0]
        w = self.w
        if isint(t): return ("int", t, v)
        if k == "bool": return ("bool", t, v)
        if k == "struct": return ("struct", t, [(i, self.build(x, c, pre)) for i, (x, c) in enumerate(zip(v, w.comps(t)))])
        if k == "tuple": return ("tuple", t, [self.build(x, c, pre) for x, c in zip(v, t[1])])
        if k == "enum": return ("variant", t, v.i, [self.build(x, c, pre) for x, c in zip(v.fs, w.enums[t[1]][1][v.i][1])])
        if v and (scalar(t[1]) or len(str(v)) % 2): return ("array", t, [self.build(x, t[1], pre) for x in v])
        a = Var(self.name("b"), t, True)
        first = v[0] if v else w.zero(t[1])
        pre.append(("let", a, ("fill", t, self.build(first, t[1], pre), ("int", ("int", "i64"), len(v)))))
        for i, x in enumerate(v[1:], 1): pre.append(("assign", (a, (), ("int", ("int", "i64"), i), ()), self.build(x, t[1], pre)))
        return ("var", t, a)

    def wrap(self, f, args):
        """A function without parameters that calls `f` with these arguments."""
        g = Fn()
        g.name, g.params, g.req, g.ens, g.wrapper = self.name("t"), [], [], [], True
        pre, xs = [], []
        for v, a in zip(f.params, args):
            e = self.build(a, v.ty, pre)
            if v.kind == "ref":
                x = Var(self.name("b"), v.ty, True)
                pre.append(("let", x, e))
                xs.append(("ref", (x, (), None, ())))
            else: xs.append(("val", e))
        refs = [x[1][0] for x in xs if x[0] == "ref"]
        r = Var("res", f.ret, False)
        pre.append(("let", r, ("call", f.ret, f, xs)))
        g.ret = ("tuple", (f.ret, BOOL) + tuple(v.ty for v in refs))
        g.body = (pre, ("tuple", g.ret, [("var", f.ret, r), ("bool", BOOL, True)] + [("var", v.ty, v) for v in refs]))
        return g


class Retry(Exception): pass


def program(seed, functions=5, runs=3, contracts=True):
    """The generator, and calls (function, arguments) with a wrapper for each."""
    k = 0
    while True:
        k += 1
        try:
            g = Gen(f"{seed}/{k}", contracts)
            calls = []
            for i in range(functions):
                f = g.function(g.chance(75))
                g.w.fns.append(f)
                for _ in range(runs if f.params else 1):
                    args = g.args(f)
                    calls.append((f, args, g.wrap(f, args) if f.params else f))
            g.w.fns += [c[2] for c in calls if c[0].params]
            return g, calls
        except Retry: pass


if __name__ == "__main__":
    import sys
    g, calls = program(int(sys.argv[1]))
    print(g.w.text(random.Random(1)))
    for f, args, t in calls:
        try: print("//", t.name, f.name, args, g.w.outcome(f, args))
        except TooLong: print("//", t.name, "too long")
