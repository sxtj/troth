#!/usr/bin/env python3
"""Random source programs with few arrays that are read for the last time soon, also in recursion and loops, for cost.py.

    lives.py DIR TROTH FIRST COUNT      writes DIR/SEED.troth, DIR/SEED.core and DIR/SEED.calls, without results that are expected
"""
import random, subprocess, sys


class Lives:
    def __init__(self, seed): self.r, self.n = random.Random(seed), 0

    def name(self): self.n += 1; return f"v{self.n}"

    def call(self, scope, out, recursive):
        """A call. `scope` has all arrays, and whether they can be changed. `d` gets smaller unless it is a function further down."""
        r = self.r
        g = r.randrange(len(self.sigs)) if recursive else r.choice(self.leaves)
        ps, ret = self.sigs[g]
        args, changed = [], set()
        for how in ps:
            can = [x for x, m in scope.items() if m and x not in changed] if how == "&mut " else list(scope)
            if not can: return
            x = r.choice(can)
            if how == "&mut ": changed.add(x)
            args.append(("&mut " if how == "&mut " else "") + x)
        text = f"f{g}({', '.join(args)}, i, {'d - 1' if recursive else 'd'})"
        if ret == "": out.append(text + ";")
        elif ret == "i64": out.append(f"x = {text};")
        else:
            can = [x for x, m in scope.items() if m]
            if can and r.random() < .6: out.append(f"{r.choice(can)} = {text};")
            else: x = self.name(); out.append(f"let mut {x} = {text};"); scope[x] = True

    def block(self, scope, size, deep):
        r, out, scope = self.r, [], dict(scope)
        for _ in range(size):
            x, a, can = r.random(), r.choice(list(scope)), [x for x, m in scope.items() if m]
            if x < .15: b = self.name(); out.append(f"let mut {b} = {a};"); scope[b] = True
            elif x < .25 and can: out.append(f"{r.choice(can)} = {a};")
            elif x < .4 and can: b = r.choice(can); out.append(f"if i < {b}.len() {{ {b}[i] = {r.choice(['x', '7', 'i as i64 % 9'])}; }}".replace("i as i64 % 9", "(i % 9) as i64"))
            elif x < .5: out.append(f"if i < {a}.len() {{ x = {a}[i]; }}")
            elif x < .55: b = self.name(); out.append(f"let mut {b} = [x; {a}.len()];"); scope[b] = True
            elif x < .8: self.call(scope, out, deep > 0 and self.d and r.random() < .6)
            elif x < .9 and deep: out.append(f"if x == {r.randint(0, 9)} {{ {self.block(scope, 2, 0)} }} else {{ {self.block(scope, 2, 0)} }}")
            elif deep:
                j = self.name(); out.append(f"let mut {j}: u64 = 0; while {j} < 3 {{ {self.block(scope, 2, 0)} {j} = {j} + 1; }}")
        self.scope = scope
        return " ".join(out)

    def program(self):
        r = self.r
        # Half of the programs have no recursion, and more functions.
        circles = r.random() < .5
        count = r.randint(2, 6) if circles else r.randint(2, 14)
        self.sigs = [([r.choice(["", "", "mut ", "&mut "]) for _ in range(r.randint(1, 3))], r.choice(["", "i64", "[i64]", "[i64]"])) for _ in range(count)]
        self.leaves, out = [], []
        for g in reversed(range(count)):
            self.d = circles and g < count - 1
            ps, ret = self.sigs[g]
            scope = {f"p{j}": how != "" for j, how in enumerate(ps)}
            heads = ", ".join(f"{'mut ' if how == 'mut ' else ''}p{j}: {'&mut ' if how == '&mut ' else ''}[i64]" for j, how in enumerate(ps))
            if not self.leaves: self.leaves = [g]; body = f"if i < p0.len() {{ x = p0[i]; }}" + (f" if i < p{ps.index('mut ')}.len() {{ p{ps.index('mut ')}[i] = x; }}" if "mut " in ps else ""); self.scope = scope
            else: body = self.block(scope, r.randint(2, 6), 1); self.leaves.append(g)
            end = {"": "", "i64": "x", "[i64]": r.choice(list(self.scope))}[ret]
            stop = {"": "return;", "i64": "return 1;", "[i64]": "return p0;"}[ret]
            out.append(f"fn f{g}({heads}, i: u64, d: u64){' -> ' + ret if ret else ''} {{ let mut x: i64 = 0; {f'if d == 0 {{ {stop} }} ' if self.d else ''}{body} {end} }}")
        self.d = circles
        body = self.block({"a": True, "b": True}, r.randint(1, 3), 1)
        out.append(f"fn main(n: u64, d: u64) -> i64 {{ if d == 0 {{ return 0; }} let mut a = [1; n]; let mut b = [2; n]; let mut i: u64 = 0; let mut x: i64 = 0; while i < n {{ {body} i = i + 1; }} x }}")
        return "\n".join(out) + "\n"


if __name__ == "__main__":
    folder, troth, first, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    kept = 0
    for seed in range(first, first + count):
        path = f"{folder}/{seed}"
        with open(path + ".troth", "w") as f: f.write(Lives(seed).program())
        core = subprocess.run([troth, "core", path + ".troth"], capture_output=True, text=True)
        if core.returncode: print(seed, (core.stdout + core.stderr)[:300]); continue
        kept += 1
        with open(path + ".core", "w") as f: f.write(core.stdout)
        with open(path + ".calls", "w") as f: f.writelines(f"{core.stdout.count('(fn ') - 1}|{n} {d}|\n" for n, d in ((5, 1), (40, 2), (40, 4)))
    print(kept, "of", count, "programs")
