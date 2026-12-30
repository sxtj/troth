#!/usr/bin/env python3
"""Random programs in which much is computed that only proofs need, or nobody: calls of lemmas in loops and branches, copies that lemmas and code
use, nested loops, recursive functions with and without a measure, enums, structs with arrays, elements and fields as `&mut` arguments.
Every operation is guarded, so nothing faults, and `troth prove` accepts most of them.

    ghost.py DIR FIRST COUNT        writes DIR/SEED.troth and DIR/SEED.calls with lines `FUNCTION ARGUMENTS`, as `troth run` takes them
"""
import random, sys

HEAD = """struct S { xs: [i64], k: i64, ok: bool }
struct D { s: S, ys: [i64], n: u64 }
enum E { None, One(i64), Many([i64], i64), Deep(S, [i64]) }
"""
TYPES = ["i64", "u64", "bool", "[i64]", "S", "D", "E"]


class Gen:
    def __init__(self, seed): self.r, self.n, self.fns = random.Random(seed), 0, []

    def name(self, p="v"): self.n += 1; return f"{p}{self.n}"
    def some(self, p): return self.r.random() < p

    def paths(self, ty, mut=False):
        """Places of a type, also fields."""
        out = []
        for x, (t, m) in self.scope.items():
            if mut and not m: continue
            out += [(x + p) for p, u in self.parts(t) if u == ty]
        return out

    def parts(self, t):
        if t == "S": return [("", t), (".xs", "[i64]"), (".k", "i64"), (".ok", "bool")]
        if t == "D": return [("", t), (".ys", "[i64]"), (".n", "u64")] + [(".s" + p, u) for p, u in self.parts("S")]
        return [("", t)]

    def exp(self, ty, deep=2):
        r, ps = self.r, self.paths(ty)
        if ps and self.some(.55): return r.choice(ps)
        if deep and self.some(.25):
            c = self.call(ty, deep - 1)
            if c: return c
        e = lambda t: self.exp(t, deep - 1)
        if deep and self.some(.12): return f"(if {e('bool')} {{ {e(ty)} }} else {{ {e(ty)} }})"
        if ty == "i64":
            if not deep: return str(r.randint(-9, 9))
            a = r.choice(self.paths("[i64]") or [None])
            kind = r.randrange(6)
            if kind == 0 and a: i = r.choice(self.paths("u64") or ["0"]); return f"(if {i} < {a}.len() {{ {a}[{i}] }} else {{ {r.randint(-9, 9)} }})"
            if kind <= 2: return f"(({e('i64')}) % 97 {r.choice('+-')} ({e('i64')}) % 89)"
            if kind == 3: return f"(({e('i64')}) % 50 * {r.randint(-3, 3)})"
            if kind == 4: return f"((({e('u64')}) % 100) as i64)"
            return str(r.randint(-9, 9))
        if ty == "u64":
            a = r.choice(self.paths("[i64]") or [None])
            if a and self.some(.4): return f"{a}.len()"
            if deep and self.some(.5): return f"(({e('u64')}) % {r.randint(1, 9)} + ({e('u64')}) % 5)"
            return str(r.randint(0, 6))
        if ty == "bool":
            if not deep: return r.choice(["true", "false"])
            t = r.choice(["i64", "u64"])
            return f"({self.exp(t, 0)} {r.choice(['<', '<=', '==', '!='])} {self.exp(t, 0)})" if self.some(.8) else f"(!{self.exp('bool', 0)})"
        if ty == "[i64]": return f"[{self.exp('i64', 0)}; {r.randint(0, 6)}]" if self.some(.6) else "[" + ", ".join(self.exp("i64", 0) for _ in range(r.randint(1, 4))) + "]"
        d = max(deep - 1, 0)
        if ty == "S": return f"(S {{ xs: {self.exp('[i64]', d)}, k: {self.exp('i64', d)}, ok: {self.exp('bool', d)} }})"
        if ty == "D": return f"(D {{ s: {self.exp('S', d)}, ys: {self.exp('[i64]', d)}, n: {self.exp('u64', d)} }})"
        if ty == "E": return r.choice(["E::None", f"E::One({self.exp('i64', d)})", f"E::Many({self.exp('[i64]', d)}, {self.exp('i64', d)})", f"E::Deep({self.exp('S', d)}, {self.exp('[i64]', d)})"])
        return "(" + ", ".join(self.exp(t, d) for t in ty) + ")"

    def call(self, ty, deep=1, only=None, less=None):
        """A call of a function with this result, if there is one and its places exist. The first argument is how deep recursion goes."""
        can = [f for f in self.fns if f["ret"] == ty and (only is None or f is only) and (f["name"] != self.this["name"] or less)]
        if not can or (self.pure and only is None): return None
        f, taken, args = self.r.choice(can), [], [less or self.r.choice(["0", "1", "2", "3"])]
        for how, t in f["ps"]:
            if how == "&mut ":
                apart = lambda p: all(not (p + ".").startswith(q + ".") and not (q + ".").startswith(p + ".") for q in taken)
                places = [p for p in self.paths(t, True) if apart(p)]
                if not places: return None
                p = self.r.choice(places); taken.append(p); args.append("&mut " + p)
            else: args.append(self.exp(t, deep))
        return f"{f['name']}({', '.join(args)})"

    def block(self, size, deep):
        outer = dict(self.scope)
        out = " ".join(self.stmt(deep) for _ in range(size))
        self.scope = {x: self.scope[x] for x in outer}
        return out

    def stmt(self, deep):
        r, x = self.r, self.r.random()
        muts = lambda t: self.paths(t, True)
        if x < .2:
            ty = r.choice(TYPES + ["[i64]"] * 4); e = self.exp(ty); v = self.name(); self.scope[v] = (ty, True)
            return f"let mut {v}: {ty} = {e};"
        if x < .33:
            ty = r.choice(TYPES + ["[i64]"] * 3); ps = muts(ty)
            if ps: return f"{r.choice(ps)} = {self.exp(ty)};"
        if x < .45 and muts("[i64]"):
            a, i = r.choice(muts("[i64]")), r.choice(self.paths("u64") + ["0", "1"])
            return f"if {i} < {a}.len() {{ {a}[{i}] = {self.exp('i64', 1)}; }}"
        if x < .5:
            # An element as a `&mut` argument.
            can = [f for f in self.fns if ("&mut ", "i64") in f["ps"] and sum(h != "" and h != "mut " for h, _ in f["ps"]) == 1 and f is not self.this]
            if can and muts("[i64]") and not self.pure:
                f, a, i = r.choice(can), r.choice(muts("[i64]")), r.choice(self.paths("u64") + ["0", "1"])
                args = ["1"] + [f"&mut {a}[{i}]" if h == "&mut " else self.exp(t, 0) for h, t in f["ps"]]
                text = f"{f['name']}({', '.join(args)})"
                if f["ret"] != "()": v = self.name(); text = f"let {v} = {text}"
                return f"if {i} < {a}.len() {{ {text}; }}"
        if x < .72:
            # Lemmas, and results that are dropped or partly read.
            f = r.choice(self.fns) if self.fns else None
            if f and f is not self.this:
                c = self.call(f["ret"], 1, only=f)
                if c and f["ret"] == "()": return c + ";"
                if c and isinstance(f["ret"], tuple):
                    vs = [self.name() for _ in f["ret"]]
                    for v, t in zip(vs, f["ret"]): self.scope[v] = (t, True)
                    return f"let ({', '.join('mut ' + v for v in vs)}) = {c};"
                if c: v = self.name(); self.scope[v] = (f["ret"], True); return f"let mut {v} = {c};"
        if x < .8 and deep:
            return f"if {self.exp('bool')} {{ {self.block(r.randint(1, 3), deep - 1)} }}" + (f" else {{ {self.block(r.randint(1, 2), deep - 1)} }}" if self.some(.5) else "")
        if x < .88 and deep:
            i, n = self.name("i"), r.randint(1, 4)
            self.scope[i] = ("u64", False)
            body = self.block(r.randint(1, 4), deep - 1)
            del self.scope[i]
            dec = "" if self.this["partial"] and self.some(.5) else f" decreases {n} - {i}"
            self.loose |= not dec
            cond = f" && {r.choice(self.paths('bool'))}" if self.paths("bool") and self.some(.3) else ""
            return f"let mut {i}: u64 = 0; while {i} < {n}{cond}{dec} {{ {body} {i} = {i} + 1; }}"
        if x < .94 and deep and self.paths("E"):
            e, a, b, s, c = self.exp("E", 0), self.name(), self.name(), self.name(), self.name()
            arms = []
            for pat, new in (("E::None", {}), (f"E::One(mut {a})", {a: "i64"}), (f"E::Many(mut {b}, {a})", {b: "[i64]"}), (f"E::Deep(mut {s}, mut {c})", {s: "S", c: "[i64]"})):
                before = dict(self.scope); self.scope.update({v: (t, True) for v, t in new.items()})
                arms.append(f"{pat} => {{ {self.block(r.randint(0, 2), deep - 1)} }}"); self.scope = before
            return f"match {e} {{ {' '.join(arms)} }}"
        if x < .97 and deep: return f"if {self.exp('bool', 1)} {{ return{self.end()}; }}"
        ps = self.paths("[i64]")
        return f"prove {r.choice(ps)}.len() >= 0;" if ps else ""

    def end(self):
        return "" if self.this["ret"] == "()" else " " + self.exp(self.this["ret"], 1)

    def function(self, i):
        r = self.r
        kind = r.random()
        ret = "()" if kind < .35 else r.choice(["i64", "u64", "[i64]", "S", "E", "bool"]) if kind < .75 else tuple(r.choice(["i64", "[i64]", "S", "u64"]) for _ in range(r.randint(2, 3)))
        ps = [(r.choice(["", "", "mut ", "&mut ", "&mut "] if ret != "()" or self.some(.4) else ["", "mut "]), r.choice(["i64", "[i64]", "[i64]", "[i64]", "S", "u64", "E", "D"])) for _ in range(r.randint(1, 4))]
        recursive = self.some(.4)
        me = {"name": f"f{i}", "ps": ps, "ret": ret, "partial": self.some(.25)}
        self.this, self.pure, self.loose = me, False, False
        self.scope = {"d": ("u64", False)} | {f"p{j}": (t, h != "") for j, (h, t) in enumerate(ps)}
        if recursive: self.fns.append(me)
        early = self.end()
        body = [self.stmt(2) for _ in range(r.randint(1, 5))]
        if recursive:
            # `d` gets smaller, and the call can be in a branch, or its result unused.
            c = self.call(ret, 1, only=me, less="d - 1")
            if c:
                v = self.name()
                use = c + ";" if ret == "()" else f"let {v} = {c};"
                body = [f"if d == 0 || d > 5 {{ return{early}; }}"] + body
                if ret not in ("()",) and not isinstance(ret, tuple) and self.some(.6): body.append(use); self.scope[v] = (ret, False)
                else: body.append(f"if {self.exp('bool', 1)} {{ {use} }}" if self.some(.5) else use)
                body += [self.stmt(1) for _ in range(r.randint(0, 2))]
            else: recursive = False; self.fns.remove(me)
        end = self.end()
        if not recursive: self.fns.append(me)
        # A function that calls a partial one is partial. `set_ranks` finds that out, but refuses a measure then.
        calls_partial = any(f"{f['name']}(" in " ".join(body) + end for f in self.fns if f is not me and f.get("is_partial"))
        me["is_partial"] = self.loose or calls_partial or (recursive and me["partial"])
        text = " ".join(body)
        if me["is_partial"]: text = __import__("re").sub(r" decreases \d+ - i\d+", "", text)
        show = lambda t: "(" + ", ".join(t) + ")" if isinstance(t, tuple) else t
        head = ", ".join(["d: u64"] + [f"{'mut ' if h == 'mut ' else ''}p{j}: {'&mut ' if h == '&mut ' else ''}{t}" for j, (h, t) in enumerate(ps)])
        dec = " decreases d" if recursive and not me["is_partial"] else ""
        return f"fn f{i}({head}){'' if ret == '()' else ' -> ' + show(ret)}{dec} {{ {text}{end} }}\n"

    def main(self):
        """Returns a few of its variables, so the rest is there for nobody."""
        r = self.r
        self.this, self.pure = {"name": "main", "ret": "()", "partial": False}, False
        self.scope = {"n": ("u64", False), "x": ("i64", False), "a": ("[i64]", True), "b": ("[i64]", True)}
        body = " ".join(self.stmt(3) for _ in range(r.randint(3, 9)))
        body = __import__("re").sub(r" decreases \d+ - i\d+", "", body) if any(f"{f['name']}(" in body for f in self.fns if f["is_partial"]) else body
        body = body.replace("return;", "return (0, a);")
        out = r.choice(self.paths("[i64]"))
        return f"fn main(n: u64, x: i64, mut a: [i64], mut b: [i64]) -> (i64, [i64]) {{ {body} ({r.choice(self.paths('i64'))}, {out}) }}\n"


def program(seed):
    g = Gen(seed)
    text = HEAD + "".join(g.function(i) for i in range(g.r.randint(2, 6)))
    return text + g.main(), g


if __name__ == "__main__":
    folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, first + count):
        text, g = program(seed)
        open(f"{folder}/{seed}.troth", "w").write(text)
        with open(f"{folder}/{seed}.calls", "w") as f:
            for a in (["0", "3", "[]", "[1]"], ["2", "-7", "[1,2,3]", "[4,5]"], ["5", "11", "[9,8,7,6,5,4,3]", "[1,2,3,4,5,6]"]): f.write("main|" + "|".join(a) + "\n")
