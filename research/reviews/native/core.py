#!/usr/bin/env python3
"""Random core programs with any ranges up to 128 bits, and an evaluator written from Semantics.lean.

    core.py DIR FIRST COUNT           writes DIR/SEED.core and DIR/SEED.calls with what the evaluator says
    core.py lean DIR TROTH TROTHCK    the same for each DIR/*.troth, with what Lean says, and compares the evaluator with it
"""
import collections, glob, random, re, subprocess, sys

MAXLEN = (1 << 63) - 1
STEPS = 30_000
sys.setrecursionlimit(100000)


class Fault(Exception): pass
class Fuel(Exception): pass
class Return(Exception): pass


def parse(text):
    stack = [[]]
    for t in re.findall(r"[()]|[^\s()]+", text):
        if t == "(": stack.append([])
        elif t == ")": x = stack.pop(); stack[-1].append(x)
        else: stack[-1].append(t)
    return stack[0]


def tdiv(a, b): return abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)


def num(e, s):
    if isinstance(e, str): return int(e)
    k = e[0]
    if k == "var": return s[e[1]]
    if k == "cast":
        n = num(e[3], s)
        if not int(e[1]) <= n <= int(e[2]): raise Fault("overflow")
        return n
    if k == "len": return len(num(e[1], s))
    if k == "idx":
        a, i = num(e[1], s), num(e[2], s)
        if not 0 <= i < len(a): raise Fault("bounds")
        return a[i]
    lo, hi, a, b = int(e[1]), int(e[2]), num(e[3], s), num(e[4], s)
    if k in ("div", "mod"):
        if b == 0: raise Fault("div-zero")
        q = tdiv(a, b)
        if not lo <= q <= hi: raise Fault("overflow")
        r = q if k == "div" else a - b * q
    else: r = {"add": a + b, "sub": a - b, "mul": a * b}[k]
    if not lo <= r <= hi: raise Fault("overflow")
    return r


def cond(b, s):
    if isinstance(b, str): return b == "true"
    k = b[0]
    if k == "var": return s[b[1]] != 0
    if k == "not": return not cond(b[1], s)
    if k == "and": return cond(b[1], s) and cond(b[2], s)
    if k == "or": return cond(b[1], s) or cond(b[2], s)
    x, y = num(b[1], s), num(b[2], s)
    return {"le": x <= y, "lt": x < y, "eq": x == y}[k]


class Machine:
    def __init__(self, fns, fuel): self.fns, self.fuel = fns, fuel

    def call(self, f, args):
        fn = self.fns[f]
        s = {x: ([] if t[0] == "arr" else 0) for x, t in fn[3][1:]} | {x: v for (x, _), v in zip(fn[2][1:], args)}
        try: self.run(fn[-1], s)
        except Return as r: return r.args[0]
        raise Fault("no-return")

    def run(self, t, s):
        self.fuel -= 1
        if self.fuel < 0: raise Fuel()
        k = t[0]
        if k == "seq": self.run(t[1], s); self.run(t[2], s)
        elif k == "assign": s[t[2]] = num(t[3], s)
        elif k == "assignb": s[t[2]] = int(cond(t[3], s))
        elif k == "store":
            i, v, a = num(t[3], s), num(t[4], s), s[t[2]]
            if not 0 <= i < len(a): raise Fault("bounds")
            s[t[2]] = a[:i] + [v] + a[i + 1:]
        elif k == "fill":
            v = num(t[3], s); s[t[2]] = [v] * max(0, num(t[4], s))
        elif k == "ite": self.run(t[3] if cond(t[2], s) else t[4], s)
        elif k == "while":
            while cond(t[2], s): self.run(t[-1], s)
        elif k == "assert":
            if not cond(t[2], s): raise Fault("assert")
        elif k == "call":
            for x, v in zip(t[2], self.call(int(t[3]), [num(a, s) for a in t[4]])): s[x] = v
        elif k == "ret": raise Return([num(a, s) for a in t[2]])


def outcome(fns, f, args, fuel=3000):
    try: rs = Machine(fns, fuel).call(f, args)
    except Fault as e: return str(e)
    except (Fuel, RecursionError): return "fuel"
    return ("done " + " ".join("(arr" + "".join(f" {n}" for n in r) + ")" if isinstance(r, list) else str(r) for r in rs)).strip()


def line(f, args, want):
    return f"{f}|" + " ".join("a:" + ",".join(map(str, a)) if isinstance(a, list) else str(a) for a in args) + f"|{want}"


POINTS = sorted({s * (1 << b) + d for b in (0, 1, 7, 8, 15, 16, 31, 32, 63, 64, 126) for s in (1, -1) for d in (-1, 0, 1)} | {(1 << 127) - 1, -(1 << 127), 0, 5, -5})


class Gen:
    def __init__(self, seed): self.r = random.Random(seed)

    def ty(self, zero=True):
        r = self.r
        if r.random() < .5: lo, hi = r.choice([(-128, 127), (0, 255), (-(1 << 63), (1 << 63) - 1), (0, (1 << 64) - 1), (0, 1), (0, 9)])
        else: lo, hi = sorted(r.choices(POINTS, k=2))
        if zero: lo, hi = min(lo, 0), max(hi, 0)
        return lo, hi

    def value(self, t):
        near = [p for p in POINTS if t[0] <= p <= t[1]] + [t[0], t[1]] * 3
        return self.r.choice(near)

    def num(self, d):
        """An expression and its range."""
        r = self.r
        ints = [(x, t) for x, (k, *t) in self.vars.items() if k == "int"]
        arrs = [(x, t) for x, (k, *t) in self.vars.items() if k == "arr"]
        x = r.random()
        if d == 0 or x < .15:
            if r.random() < .6 and ints: v, t = r.choice(ints); return f"(var {v})", tuple(t)
            n = r.choice(POINTS + [0, 1, 2, 3] * 25); return str(n), (n, n)
        if x < .18: t = self.ty(False); return f"(cast {t[0]} {t[1]} {self.num(d - 1)[0]})", t
        if x < .32 and arrs: return f"(len (var {r.choice(arrs)[0]}))", (0, MAXLEN)
        if x < .5 and arrs:
            v, t = r.choice(arrs)
            i = str(r.randint(0, 2)) if r.random() < .8 else f'(mod 0 {MAXLEN} (len (var {r.choice(arrs)[0]})) (len (var {v})))' if r.random() < .8 else self.num(d - 1)[0]
            return f"(idx (var {v}) {i})", tuple(t)
        t = self.ty(False) if r.random() < .15 else (-(1 << 127), (1 << 127) - 1)
        return f"({r.choice(['add', 'sub', 'mul', 'add', 'sub', 'mul', 'div', 'mod'])} {t[0]} {t[1]} {self.num(d - 1)[0]} {self.num(d - 1)[0]})", t

    def into(self, want, d=2):
        """One whose range is in `want`."""
        for _ in range(4):
            e, t = self.num(d)
            if want[0] <= t[0] and t[1] <= want[1]: return e
        if self.r.random() < .12: return f"(cast {want[0]} {want[1]} {e})"
        same = [f"(var {v})" for v, t in self.vars.items() if t == ("int", *want)] * 2
        return self.r.choice(same + [str(self.value(want))])

    def cond(self, d):
        r, x = self.r, self.r.random()
        if d == 0 or x < .5: return f"({r.choice(['le', 'lt', 'eq'])} {self.num(1)[0]} {self.num(1)[0]})"
        if x < .55: return r.choice(["true", "false"])
        if x < .65: return f"(not {self.cond(d - 1)})"
        ints = [v for v, t in self.vars.items() if t[0] == "int"]
        if x < .7 and ints: return f"(var {r.choice(ints)})"
        return f"({r.choice(['and', 'or'])} {self.cond(d - 1)} {self.cond(d - 1)})"

    def arg(self, t):
        if t[0] == "int": return self.into(t[1:])
        same = [v for v, u in self.vars.items() if u == t]
        return f"(var {self.r.choice(same)})" if same else None

    def stmt(self, d):
        r = self.r
        x = r.random()
        v = r.choice(list(self.vars)); t = self.vars[v]
        if x < .2: return "(skip)" if t[0] == "arr" or r.random() < .1 else f"(assign 0 {v} {self.into(t[1:])})"
        if x < .45 and t[0] == "arr":
            y = r.random()
            if y < .4:
                i = r.randint(0, 2) if r.random() < .8 else self.num(1)[0]
                s = f"(store 0 {v} {i} {self.into(t[1:])})"
                return s if r.random() < .3 else f"(ite 0 (and (le 0 {i}) (lt {i} (len (var {v})))) {s} (skip))"
            if y < .6: return f"(fill 0 {v} {self.into(t[1:])} {r.randint(0, 5) if r.random() < .8 else f'(cast 0 4 {self.num(1)[0]})'})"
            return f"(assign 0 {v} {self.arg(t)})"
        bools = [v for v, t in self.vars.items() if t[0] == "int" and t[1] <= 0 and t[2] >= 1]
        if x < .5 and bools: return f"(assignb 0 {r.choice(bools)} {self.cond(2)})"
        if x < .51: return f"(assert 0 {self.cond(1)})"
        if x < .72:
            f = r.randrange(len(self.sigs)); ps, rs = self.sigs[f]
            xs, args = [], [self.arg(p) for p in ps]
            for u in rs:
                fit = [v for v, w in self.vars.items() if v not in xs and w[0] == u[0] and (w == u or u[0] == "int" and w[1] <= u[1] and u[2] <= w[2])]
                if not fit: return "(skip)"
                xs.append(r.choice(fit))
            return "(skip)" if None in args else f"(call 0 ({' '.join(map(str, xs))}) {f} ({' '.join(args)}))"
        if x < .76:
            args = [self.arg(u) for u in self.rets]
            return f"(ret 0 ({' '.join(args)}))" if None not in args and r.random() < .5 else "(skip)"
        if d == 0: return "(skip)"
        if x < .88: return f"(ite 0 {self.cond(1)} {self.block(d - 1)} {self.block(d - 1)})"
        return f"(while 0 {self.cond(1)} true {self.block(d - 1)})"

    def block(self, d):
        s = self.stmt(d)
        for _ in range(self.r.randint(0, 3)): s = f"(seq {self.stmt(d)} {s})" if self.r.random() < .5 else f"(seq {s} {self.stmt(d)})"
        return s

    def program(self):
        r = self.r
        kinds = [("arr", *self.ty()) for _ in range(2)] + [("int", *self.ty()) for _ in range(3)]
        pick = lambda n: [r.choice(kinds) for _ in range(r.randint(0, n))]
        self.sigs = [(pick(3), pick(3)) for _ in range(r.randint(1, 3))]
        out = []
        for i, (ps, rs) in enumerate(self.sigs):
            ls = [r.choice(kinds) for _ in range(r.randint(1, 4))] + kinds[:2]
            self.vars = dict(enumerate(ps + ls)); self.rets = rs
            n = len(ps)
            show = lambda ts, at: " ".join(f"({j + at} ({k} {lo} {hi}))" for j, (k, lo, hi) in enumerate(ts))
            body = f"(seq {self.block(2)} {self.block(2)})"
            for v, t in self.vars.items():
                if t[0] == "arr" and v >= n and r.random() < .9: body = f"(seq (fill 0 {v} {self.value(t[1:])} {r.randint(3, 5)}) {body})"
            args = [self.arg(u) for u in rs]
            if None not in args and r.random() < .95: body = f"(seq {body} (ret 0 ({' '.join(args)})))"
            out.append(f"(fn f (params {show(ps, 0)}) (locals {show(ls, n)}) (rets {show(rs, 100)}) (req true) (ens true) {body})")
        text = "(program " + "\n".join(out) + ")"
        fns, calls = parse(text)[0][1:], []
        for f, (ps, _) in enumerate(self.sigs):
            for _ in range(4):
                args = [[self.value(t[1:]) for _ in range(r.choice([0, 3, 3, 4, 5, 5]))] if t[0] == "arr" else self.value(t[1:]) for t in ps]
                want = outcome(fns, f, args)
                if want != "fuel": calls.append(line(f, args, want))
        return text, "\n".join(calls)


def lean(folder, troth, trothck):
    """Lowers DIR/*.troth and takes what to expect from `trothck run`. The evaluator above has to agree with it."""
    counts = collections.Counter()
    for f in sorted(glob.glob(f"{folder}/*.troth")):
        name, src = f[:-6], open(f).read()
        run = lambda *c, text="": subprocess.run(c, input=text, capture_output=True, text=True)
        tree = run(troth, "tree", f)
        if tree.returncode:
            counts["not a program"] += 1
            continue
        open(name + ".tree", "w").write(tree.stdout)
        text = run(trothck, "core", name + ".tree").stdout
        fns, calls = parse(text)[0][1:], []
        lines = [l.split(None, 3)[2:] for l in src.splitlines() if l.startswith("// call: ")]
        lines = [([g[1] for g in fns].index(g), args) for g, args in lines]
        out = run(trothck, "run", name + ".tree", text="".join(f"(run {g} {STEPS} ({args}))\n" for g, args in lines)).stdout
        for (g, args), answer in zip(lines, out.splitlines(), strict=True):
            (answer,), args = parse(answer), [[int(n) for n in a[1:]] if isinstance(a, list) else int(a) for a in parse(args)]
            if answer[0] not in ("done", "fault"):
                counts[answer[0]] += 1
                continue
            show = lambda v: "(" + " ".join(v) + ")" if isinstance(v, list) else v
            want = " ".join(["done", *map(show, answer[1])]) if answer[0] == "done" else answer[1]
            mine = outcome(fns, g, args, 10 * STEPS)
            assert mine == want, f"the evaluator is wrong: {f} {g} {args}\n{mine}\n{want}"
            calls.append(line(g, args, want))
        open(name + ".core", "w").write(text)
        open(name + ".calls", "w").write("\n".join(calls) + "\n")
    print(dict(counts))


if __name__ == "__main__":
    if sys.argv[1] == "lean":
        lean(*sys.argv[2:])
    else:
        folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
        for seed in range(first, first + count):
            text, calls = Gen(seed).program()
            open(f"{folder}/{seed}.core", "w").write(text)
            open(f"{folder}/{seed}.calls", "w").write(calls + "\n")
