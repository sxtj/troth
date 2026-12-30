#!/usr/bin/env python3
"""Random obligations. randobs.py wild|facts FIRST COUNT > FILE
wild: anything that `Ob::read` takes, with bound variables from nowhere, integers used as arrays, and numbers at the ends of 128 bits.
facts: what a program knows, with quantified facts, links between arrays, products and joins, and goals that often follow, taken apart by `goal.rs`."""
import random, sys
MAX, MIN = 2**127 - 1, -2**127
I64 = "(arr -9223372036854775808 9223372036854775807)"

class Wild:
    def __init__(self, seed): self.r = random.Random(seed)
    def lit(self):
        r = self.r
        return str(r.choice([0, 1, -1, 2, 3, 7, r.randint(-9, 9), r.randint(-9, 9), 2**63 - 1, -2**63, 2**64 - 1, MAX, MIN, MIN + 1, MAX - 1, 2**126, -2**126, 2**62, -2**62 - 1]))
    def var(self): return self.r.choice([0, 0, 1, 1, 2, 2, 3, 4, 5, 6] + self.high)
    def term(self, d):
        r, t = self.r, lambda: self.term(d - 1)
        if d <= 0 or r.random() < .25: return self.lit() if r.random() < .4 else f"(var {self.var()})" if r.random() < .8 else f"(bvar {r.choice([0, 0, 0, 1, 1, 2, 5])})"
        k = r.randrange(12)
        if k < 6: return f"({r.choice(['add', 'sub', 'mul', 'mul', 'div', 'mod'])} {t()} {t()})"
        if k < 7: return f"(len {t()})"
        if k < 10: return f"(sel {t()} {t()})"
        return f"(upd {t()} {t()} {t()})"
    def form(self, d):
        r, f, t = self.r, lambda: self.form(d - 1), lambda: self.term(r.choice([0, 1, 1, 2, 3]))
        if d <= 0 or r.random() < .3:
            k = r.randrange(12)
            if k < 8: return f"({r.choice(['le', 'lt', 'eq'])} {t()} {t()})"
            if k == 8: return r.choice(["true", "false"])
            if k == 9: return f"({r.choice(['aeq', 'perm'])} {t()} {t()})"
            lo, hi = sorted([int(self.lit()), int(self.lit())]) if r.random() < .9 else (5, -5)
            return f"(hasty {t()} ({r.choice(['int', 'arr'])} {lo} {hi}))"
        k = r.randrange(10)
        if k < 2: return f"(not {f()})"
        if k < 7: return f"({r.choice(['and', 'or', 'imp'])} {f()} {f()})"
        return f"(all {t()} {t()} {f()})"
    def ob(self):
        r = self.r
        self.high = [4294967295, 4294967294] if r.random() < .1 else []
        hyps = [self.form(r.choice([0, 1, 2, 3])) for _ in range(r.randint(0, 8))]
        return f"(ob 0 0 wild ({' '.join(hyps)}) {self.form(r.choice([1, 2, 4]))} ())"

class Facts:
    """Arrays 0..A-1 of one length n = var 20, integers 10..15."""
    def __init__(self, seed): self.r = random.Random(seed)
    def int(self, d=1):
        r = self.r
        if d == 0 or r.random() < .5: return r.choice([f"(var {r.randint(10, 15)})", str(r.randint(-3, 9)), "(var 20)"])
        if r.random() < .6: return f"({r.choice(['add', 'sub'])} {self.int(0)} {self.int(0)})"
        return f"(sel (var {r.randrange(self.a)}) {self.int(0)})"
    def body(self, x):
        r = self.r; s = f"(sel (var {x}) (bvar 0))"
        k = r.randrange(5)
        if k == 0: return f"(le {self.int(0)} {s})"
        if k == 1: return f"(lt {s} {self.int(0)})"
        if k == 2: return f"(imp (lt (bvar 0) {self.int(0)}) (eq {s} {self.int(0)}))"
        if k == 3: return f"(or (eq {s} {self.int(0)}) (le {s} {self.int(0)}))"
        return f"(and (le {self.int(0)} {s}) (lt {s} {self.int(0)}))"
    def ob(self):
        r = self.r; self.a = r.randint(2, 8)
        hyps = [f"(hasty (var {x}) {I64})" for x in range(self.a)] + [f"(eq (len (var {x})) (var 20))" for x in range(self.a)] + [f"(hasty (var {i}) (int 0 100))" for i in range(10, 16)]
        quant = []
        for _ in range(r.randint(1, 10)):
            x, y, k = r.randrange(self.a), r.randrange(self.a), r.random()
            hi = r.choice(["(var 20)", "(var 20)", f"(var {r.randint(10, 15)})"])
            if k < .35: quant.append((x, f"(all 0 {hi} (eq (sel (var {x}) (bvar 0)) (sel (var {y}) (bvar 0))))"))
            elif k < .45: quant.append((x, f"(all 0 {hi} (all 0 {hi} (imp (lt (bvar 1) (bvar 0)) (le (sel (var {x}) (bvar 1)) (sel (var {x}) (bvar 0))))))"))
            elif k < .55: quant.append((x, f"(aeq (var {x}) (var {y}))"))
            else: quant.append((x, f"(all 0 {hi} {self.body(x)})"))
        hyps += [q for _, q in quant]
        for _ in range(r.randint(0, 8)):
            k = r.random()
            if k < .5: hyps.append(f"({r.choice(['le', 'lt', 'eq'])} {self.int()} {self.int()})")
            elif k < .7: c = f"(lt {self.int(0)} {self.int(0)})"; v = r.randint(10, 15); hyps += [f"(imp {c} (eq (var {v}) {self.int(0)}))", f"(imp (not {c}) (eq (var {v}) {self.int(0)}))"]
            elif k < .85: hyps.append(f"(le (mul {self.int(0)} {self.int(0)}) {self.int(0)})")
            else: hyps.append(f"(eq (var {r.randint(10, 15)}) ({r.choice(['div', 'mod'])} {self.int(0)} {r.choice(['7', '2', '(var 11)'])}))")
        r.shuffle(hyps)
        def goal(d):
            if d and r.random() < .5: return f"(and {goal(d - 1)} {goal(d - 1)})"
            if d and r.random() < .3: return f"(imp {self.atom()} {goal(d - 1)})"
            if r.random() < .55:  # a hypothesis again, with another name for the array, which a link may allow
                x, q = r.choice(quant); return q.replace(f"(sel (var {x})", f"(sel (var {r.randrange(self.a)})", 1) if r.random() < .5 else q
            return self.atom()
        return f"(ob 0 0 facts ({' '.join(hyps)}) {goal(r.randint(0, 3))} ())"
    def atom(self): return f"({self.r.choice(['le', 'lt', 'eq'])} {self.int()} {self.int()})"

kind = {"wild": Wild, "facts": Facts}[sys.argv[1]]
for seed in range(int(sys.argv[2]), int(sys.argv[2]) + int(sys.argv[3])): print(kind(seed).ob())
