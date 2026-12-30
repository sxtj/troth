#!/usr/bin/env python3
"""Random core programs in which most functions only read their arrays, so that most parameters are references.

    refs.py DIR FIRST COUNT      writes DIR/SEED.core and DIR/SEED.calls, as ../native/core.py does, whose evaluator this uses

All arrays have one type, so any of them can be assigned to any other. Any function may call any function, also itself and later
ones, with one array for several parameters. Reading functions move references around in branches and loops, and return early.
"""
import os, random, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "native"))
from core import Gen, line, outcome, parse

BYTE, INDEX = (0, 255), (0, 9)
ARR, INT, SMALL = ("arr", *BYTE), ("int", *BYTE), ("int", *INDEX)


class Refs(Gen):
    def pick(self, t): return self.r.choice([v for v, u in self.vars.items() if u == t])

    def read(self):
        """A number from 0 to 255."""
        r, a, i = self.r, self.pick(ARR), self.pick(SMALL)
        x = r.random()
        if x < .2: return f"(mod 0 255 (len (var {a})) 256)"
        if x < .3: return f"(var {self.pick(INT)})"
        if x < .4: return str(r.randint(0, 255))
        if x < .7: return f"(idx (var {a}) {0 if r.random() < .95 else r.choice([1, f'(var {i})'])})"
        return f"(mod 0 255 (add 0 510 {self.read()} {self.read()}) 256)"

    def cond(self, _=0):
        r = self.r
        return r.choice([f"(lt {self.read()} {self.read()})", f"(lt (var {self.pick(SMALL)}) (len (var {self.pick(ARR)})))",
                         f"(eq (len (var {self.pick(ARR)})) (len (var {self.pick(ARR)})))", f"(var {self.pick(SMALL)})"])

    def arg(self, t):
        if t == ARR: return f"(var {self.pick(ARR)})"
        if t == SMALL: return self.r.choice([f"(var {self.pick(SMALL)})", str(self.r.randint(0, 9)), f"(div 0 9 (var {self.pick(SMALL)}) 2)"])
        return self.read()

    def stmt(self, d):
        r, x = self.r, self.r.random()
        if x < .28: return f"(assign 0 {self.pick(ARR)} (var {self.pick(ARR)}))"
        if x < .4: return f"(assign 0 {self.pick(INT)} {self.read()})"
        if x < .46: return f"(assign 0 {self.pick(SMALL)} {self.arg(SMALL)})"
        if x < .66:
            # Reading functions call each other, and the others call anything.
            f = r.choice([g for g in range(len(self.sigs)) if self.changes or self.reads[g] or r.random() < .1] or [self.me])
            ps, rs = self.sigs[f]
            xs = []
            for u in rs:
                fit = [v for v, w in self.vars.items() if w == u and v not in xs]
                if not fit: return "(skip)"
                xs.append(r.choice(fit))
            one = self.arg(ARR)  # often the same array more than once
            args = [one if u == ARR and r.random() < .4 else self.arg(u) for u in ps]
            return f"(call 0 ({' '.join(map(str, xs))}) {f} ({' '.join(args)}))"
        if x < .72: return f"(ite 0 {self.cond()} (ret 0 ({' '.join(self.arg(u) for u in self.rets)})) (skip))"
        if self.changes and x < .82:
            a = self.pick(ARR)
            if r.random() < .3: return f"(fill 0 {a} {self.read()} {r.choice([0] + [1, 2, 3, 5] * 5)})"
            return f"(ite 0 (lt 0 (len (var {a}))) (store 0 {a} 0 {self.read()}) (skip))"
        if d == 0: return "(skip)"
        if x < .92: return f"(ite 0 {self.cond()} {self.block(d - 1)} {self.block(d - 1)})"
        k = self.pick(SMALL)
        return f"(while 0 (lt (var {k}) 9) true (seq {self.block(d - 1)} (assign 0 {k} (add 0 9 (var {k}) 1))))"

    def program(self):
        r = self.r
        count = r.randint(2, 6)
        self.reads = [r.random() < .7 for _ in range(count)]
        self.sigs = [([ARR] * r.randint(1, 4) + [INT, SMALL][:r.randint(0, 2)], [INT] * r.randint(0, 2) if read else [ARR] * r.randint(0, 3) + [INT] * r.randint(0, 1)) for read in self.reads]
        for ps, _ in self.sigs: r.shuffle(ps)
        out = []
        for i, (ps, rs) in enumerate(self.sigs):
            self.me, self.rets, self.changes = i, rs, not self.reads[i] or r.random() < .1
            ls = [ARR] * r.randint(1, 3) + [INT] * 2 + [SMALL] * 2
            r.shuffle(ls)
            self.vars, n = dict(enumerate(ps + ls)), len(ps)
            show = lambda ts, at: " ".join(f"({j + at} ({k} {lo} {hi}))" for j, (k, lo, hi) in enumerate(ts))
            body = f"(seq {self.block(2)} (seq {self.block(2)} (ret 0 ({' '.join(self.arg(u) for u in rs)}))))"
            # An array of its own is empty at first, and most programs would soon end with `bounds`.
            for v, t in list(self.vars.items())[n:]:
                if t == ARR and r.random() < .95:
                    first = f"(fill 0 {v} {r.randint(0, 255)} 2)" if self.changes and r.random() < .5 else f"(assign 0 {v} (var {ps.index(ARR)}))"
                    body = f"(seq {first} {body})"
            out.append(f"(fn f (params {show(ps, 0)}) (locals {show(ls, n)}) (rets {show(rs, 100)}) (req true) (ens true) {body})")
        text = "(program " + "\n".join(out) + ")"
        fns, calls = parse(text)[0][1:], []
        for f, (ps, _) in enumerate(self.sigs):
            for _ in range(4):
                args = [[r.randint(0, 255) for _ in range(r.choice([0] + [1, 2, 3, 9, 9, 9] * 4))] if t == ARR else r.randint(t[1], t[2]) for t in ps]
                want = outcome(fns, f, args)
                if want != "fuel": calls.append(line(f, args, want))
        return text, "\n".join(calls)


if __name__ == "__main__":
    folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, first + count):
        text, calls = Refs(seed).program()
        with open(f"{folder}/{seed}.core", "w") as f: f.write(text)
        with open(f"{folder}/{seed}.calls", "w") as f: f.write(calls + "\n")
