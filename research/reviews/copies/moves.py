#!/usr/bin/env python3
"""Random source programs in which most statements move whole arrays, for `compare` and `serve.py`.

    moves.py DIR FIRST COUNT           writes DIR/SEED.troth, with lines `// call: entry CORE-ARGUMENTS`
    moves.py serve DIR FIRST COUNT     programs with `start` and `step` that can be proved

More than ../native/arrays.py: chains `x = y; z = x;`, swaps, shadowed names, calls inside of arguments, arrays of structs and enums, arrays that only a
`prove` or a contract reads, early returns between a copy and its use, and results that leave out most variables.
"""
import random, sys

HELP = """struct S { f: [i64], g: [i64], n: i64 }
struct P { x: i64, y: bool }
enum E { None, One([i64], i64), Two([i64], [i64]) }
enum C { Red, Blue(i64) }
fn set(mut a: [i64], x: i64) -> [i64] { if a.len() > 0 { a[0] = x; } a }
fn look(a: [i64]) -> i64 { if a.len() > 0 { a[0] } else { 7 } }
fn same(a: [i64], x: i64) -> i64 { if a.len() > 1 { a[1] % 100 + x % 100 } else { x % 10 } }
fn bump(a: &mut [i64]) -> i64 { if a.len() > 0 { a[0] = (a[0] + 1) % 100; } a.len() as i64 }
fn mix(a: [i64], b: &mut [i64]) -> i64 { if a.len() > 0 && b.len() > 0 { b[0] = (a[0] + 3) % 100; a[0] } else { 1 } }
fn swap(a: &mut [i64], b: &mut [i64]) { let t = a; a = b; b = t; }
fn pair(a: [i64], b: [i64]) -> ([i64], [i64]) { (b, a) }
fn pick(a: [i64], b: [i64], x: i64) -> [i64] { if x % 2 == 0 { a } else { b } }
fn take(a: &mut [i64], b: [i64]) -> [i64] { let old_a = a; a = b; old_a }
fn down(a: [i64], n: i64) -> i64 { if n <= 0 { look(a) } else { let b = [(look(a) + n) % 100; 2]; down(b, n - 1) + look(a) % 10 } }
fn onward(a: [i64], n: i64) -> [i64] { if n <= 0 { a } else { onward(set(a, n), n - 1) } }
fn elem(x: &mut i64, a: [i64]) { x = (x + look(a)) % 100; }
fn field(s: &mut S) -> [i64] { let t = s.f; s.f = s.g; s.g = [s.n % 100; 2]; t }
fn lemma(a: [i64], b: [i64]) requires { a.len() == a.len() } ensures { b.len() == b.len() } { let mut c = a; if c.len() > 0 { c[0] = 1; } prove c.len() == a.len(); }
"""


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.ghost = 0

    def new(self, env, t):
        # A name that hides another one, now and then.
        old = [v for v, u, _ in env if u == t and v[0] != "k"]
        if old and self.r.random() < .15: return self.r.choice(old)
        self.n += 1
        return f"v{self.n}"

    def of(self, env, t, m=False): return [v for v, u, mut in dict((v[0], v) for v in env).values() if u == t and (mut or not m)]

    def places(self, env, m=False):
        """All arrays of i64."""
        return self.of(env, "A", m) + [f"{s}.{f}" for s in self.of(env, "S", m) for f in "fg"] + ([f"{t}.{i}" for t in self.of(env, "T") for i in (0, 1)] if not m else [])

    def index(self, a):
        x = self.r.random()
        return f"{self.r.randint(0, 1)}" if x < .93 else self.r.choice(["2", "n as u64 % 4"]) if x < .97 else f"{a}.len() - 1"

    def num(self, env, d=1):
        r, x = self.r, self.r.random()
        a = r.choice(self.places(env))
        if d == 0 or x < .2: return r.choice([str(r.randint(0, 50)), "n", f"{a}[{self.index(a)}]"] + self.of(env, "i"))
        if x < .45: return f"{a}[{self.index(a)}]"
        if x < .53: return f"look({self.arr(env, d - 1)})"
        if x < .63: return f"same({self.arr(env, 0)}, {self.num(env, d - 1)})"
        if x < .68: return f"bump(&mut {r.choice(self.places(env, True))})"
        if x < .73: return f"mix({self.arr(env, 0)}, &mut {r.choice(self.places(env, True))})"
        if x < .76: return f"down({self.arr(env, 0)}, {r.randint(0, 3)})"
        if x < .81: return f"({a}.len() as i64)"
        if x < .86 and self.of(env, "Q"): q = r.choice(self.of(env, "Q")); return f"{q}[{self.index(q)}].x"
        if x < .9: return f"(if {self.cond(env)} {{ {self.num(env, 0)} }} else {{ {self.num(env, 0)} }})"
        return f"(({self.num(env, d - 1)} % 100 + {self.num(env, d - 1)} % 100) % 100)"

    def cond(self, env, pure=False):
        a, r = self.r.choice(self.places(env)), self.r
        e = r.choice([f"{a}[0]", f"{a}.len() as i64", "n"] + self.of(env, "i")) if pure or r.random() < .7 else self.num(env)
        return f"{e} {r.choice(['<', '>', '==', '!='])} {r.randint(0, 6)}"

    def arr(self, env, d=1):
        r, x = self.r, self.r.random()
        if d == 0 or x < .5: return r.choice(self.places(env))
        if x < .6: return f"set({self.arr(env, d - 1)}, {self.num(env, d - 1)})"
        if x < .66: return f"pick({self.arr(env, d - 1)}, {self.arr(env, d - 1)}, {self.num(env, 0)})"
        if x < .7: return f"take(&mut {r.choice(self.places(env, True))}, {self.arr(env, 0)})"
        if x < .73 and self.of(env, "S", True): return f"field(&mut {r.choice(self.of(env, 'S', True))})"
        if x < .77: return f"onward({self.arr(env, 0)}, {r.randint(0, 2)})"
        if x < .83: return f"(if {self.cond(env)} {{ {self.arr(env, d - 1)} }} else {{ {self.arr(env, d - 1)} }})"
        if x < .87: return f"pair({self.arr(env, d - 1)}, {self.arr(env, d - 1)}).{r.randint(0, 1)}"
        if x < .91 and self.of(env, "E"):
            e = r.choice(self.of(env, "E"))
            return f"(match {e} {{ E::One(p, _) => {r.choice(['p', 'set(p, 4)'])}, E::Two(p, q) => {r.choice('pq')}, _ => {r.choice(self.places(env))} }})"
        return f"[{self.num(env, 0)}; {r.choice([1, 2, 2, 3, 3])}]"

    def value(self, env, t):
        r = self.r
        if t == "A": return self.arr(env)
        if t == "i": return self.num(env)
        own = self.of(env, t)
        if own and r.random() < .4: return r.choice(own)
        if t == "S": return f"S {{ f: {self.arr(env)}, g: {self.arr(env)}, n: {self.num(env, 0)} }}"
        if t == "T": return r.choice([f"({self.arr(env)}, {self.arr(env)})", f"pair({self.arr(env)}, {self.arr(env)})"])
        if t == "E": return r.choice(["E::None", f"E::One({self.arr(env)}, {self.num(env, 0)})", f"E::Two({self.arr(env)}, {self.arr(env)})"])
        if t == "Q": return f"[P {{ x: {self.num(env, 0)}, y: {self.cond(env)} }}; {r.randint(1, 3)}]"
        if t == "C": return f"[{r.choice(['C::Red', f'C::Blue({self.num(env, 0)})'])}; 2]"

    TYPES = {"A": "[i64]", "S": "S", "T": "([i64], [i64])", "E": "E", "Q": "[P]", "C": "[C]", "i": "i64"}

    def some_type(self): return self.r.choice("AAAAAAASSTEEQCi")

    def stmt(self, env, d, loops):
        r, x = self.r, self.r.random()
        a = r.choice(self.places(env, True))
        if x < .16:
            t = self.some_type()
            e, v, m = self.value(env, t), self.new(env, t), r.random() < .8
            env.append((v, t, m))
            return f"let {'mut ' if m else ''}{v}: {self.TYPES[t]} = {e};"
        if x < .34: return f"{a} = {self.arr(env, 0 if r.random() < .7 else 1)};"
        if x < .38:
            b = r.choice(self.places(env, True))
            if a != b:
                self.n += 1
                return f"let w{self.n} = {a}; {a} = {b}; {b} = w{self.n};"
        if x < .5: return f"{a}[{self.index(a)}] = {self.num(env)};"
        if x < .54:
            t = r.choice("STEQCi")
            own = self.of(env, t, True)
            if own: return f"{r.choice(own)} = {self.value(env, t)};"
        if x < .57 and self.of(env, "Q", True):
            q = r.choice(self.of(env, "Q", True))
            return r.choice([f"{q}[{self.index(q)}].x = {self.num(env)};", f"elem(&mut {q}[{self.index(q)}].x, {self.arr(env, 0)});"])
        if x < .62:
            b = r.choice(self.places(env, True))
            root = lambda p: p.split(".")[0]
            if a != b: return r.choice([f"swap(&mut {a}, &mut {b});", f"elem(&mut {a}[{self.index(a)}], {b});"])
            return f"mix({a}, &mut {a});"
        if x < .67:
            b = r.choice(self.places(env))
            return r.choice([f"prove {a}.len() == {b}.len() || true;", f"lemma({a}, {b});", f"let g{self.n} = {a}; prove g{self.n}.len() == {b}.len() || {a}.len() > 0 || true;"])
        if x < .7: return f"if {self.cond(env)} {{ return ({', '.join(self.value(env, t) for t in self.ret)}); }}"
        if x < .71: return f"assert {self.cond(env)};"
        if x < .77:
            u, v = self.new(env, "A"), self.new([], "A")
            e = self.value(env, "T")
            env += [(u, "A", True), (v, "A", True)]
            return f"let (mut {u}, mut {v}) = {e};"
        if x < .82 and self.of(env, "E"):
            self.n += 1
            u, v, w = (f"m{self.n}{c}" for c in "uvw")
            one = self.block(env + [(u, "A", True)], d - 1, loops, 2)
            two = self.block(env + [(v, "A", True), (w, "A", True)], d - 1, loops, 2)
            return f"match {self.r.choice(self.of(env, 'E'))} {{ E::None => {{ }} E::One(mut {u}, _) => {{ {one} }} E::Two(mut {v}, mut {w}) => {{ {two} }} }}"
        if d > 0 and x < .91:
            return f"if {self.cond(env)} {{ {self.block(env, d - 1, loops, 3)} }}" + (f" else {{ {self.block(env, d - 1, loops, 3)} }}" if r.random() < .5 else "")
        if d > 0 and loops < 2:
            self.n += 1
            k = f"k{self.n}"
            more = f" && {self.cond(env, True)}" if r.random() < .4 else ""
            return f"let mut {k} = 0; while {k} < {r.randint(0, 4)}{more} {{ {self.block(env + [(k, 'i', False)], d - 1, loops + 1, 4)} {k} = {k} + 1; }}"
        return ""

    def block(self, env, d, loops, most):
        env = list(env)
        return "\n".join(self.stmt(env, max(d, 0), loops) for _ in range(self.r.randint(1, most)))

    def program(self):
        r = self.r
        self.ret = [r.choice("AAAiS") for _ in range(r.randint(2, 4))]
        env = [("a", "A", True), ("b", "A", True), ("n", "i", False)]
        body = []
        for _ in range(r.randint(0, 2)): body.append(self.stmt(env, 0, 0))
        body += [self.stmt(env, 2, 0) for _ in range(r.randint(2, 10))]
        last = f"({', '.join(self.value(env, t) if r.random() < .3 or not self.of(env, t) else r.choice(self.of(env, t)) for t in self.ret)})"
        ret = f"({', '.join(self.TYPES[t] for t in self.ret)})"
        calls = [f"// call: entry (arr {r.randint(0, 9)} {r.randint(0, 9)} {r.randint(0, 9)}) (arr{''.join(f' {r.randint(0, 9)}' for _ in range(r.choice([3, 3, 3, 1])))}) {r.randint(0, 6)}" for _ in range(6)]
        return "\n".join(calls) + "\n" + HELP + f"fn entry(mut a: [i64], mut b: [i64], n: i64) -> {ret} {{\n" + "\n".join(x for x in body if x) + f"\n{last} }}\n"


SERVE = """struct S { f: [u8], g: [u8], n: u8 }
fn set(mut a: [u8], x: u8) -> [u8] { if a.len() > 0 { a[0] = x; } a }
fn look(a: [u8]) -> u8 { if a.len() > 0 { a[0] } else { 7 } }
fn mix(a: [u8], b: &mut [u8]) -> u8 { if a.len() > 0 && b.len() > 0 { b[0] = a[0]; a[0] } else { 1 } }
fn swap(a: &mut [u8], b: &mut [u8]) { let t = a; a = b; b = t; }
fn pick(a: [u8], b: [u8], x: u8) -> [u8] { if x < 100 { a } else { b } }
fn out(a: [u8]) -> [u8] { if a.len() > 0 { a } else { [46; 1] } }
fn start() -> S { S { f: [65; 3], g: [66; 2], n: 0 } }
"""


def serve(seed):
    r = random.Random(seed)
    env = ["s.f", "s.g", "input"]
    mut = ["s.f", "s.g"]
    n = [0]
    pick = lambda: r.choice(env)
    byte = lambda: r.choice(["67", "s.n", f"look({pick()})", f"mix({pick()}, &mut {r.choice(mut)})", str(r.randint(97, 122))])
    arr = lambda: r.choice([pick(), pick(), pick(), f"set({pick()}, {byte()})", f"pick({pick()}, {pick()}, {byte()})", f"[{byte()}; {r.randint(0, 3)}]"])

    def stmt(d):
        x = r.random()
        if x < .3: return f"{r.choice(mut)} = {arr()};"
        if x < .5:
            n[0] += 1
            e = arr()
            env.append(f"v{n[0]}"); mut.append(f"v{n[0]}")
            return f"let mut v{n[0]}: [u8] = {e};"
        if x < .6: a = r.choice(mut); return f"if {a}.len() > 1 {{ {a}[1] = {r.choice(['88', 's.n', 'look(input)'])}; }}"
        if x < .65: return f"s.n = {byte()};"
        if x < .7:
            a, b = r.choice(mut), r.choice(mut)
            if a != b: return f"swap(&mut {a}, &mut {b});"
        if x < .8: return f"if {byte()} < {r.randint(60, 120)} {{ return (s, out({pick()})); }}"
        if d and x < .9:
            size = len(env), len(mut)
            body = " ".join(stmt(d - 1) for _ in range(r.randint(1, 3)))
            del env[size[0]:], mut[size[1]:]
            return f"if {pick()}.len() < {r.randint(1, 5)} {{ {body} }}"
        if d:
            size = len(env), len(mut)
            n[0] += 1
            k = f"k{n[0]}"
            body = " ".join(stmt(0) for _ in range(r.randint(1, 3)))
            del env[size[0]:], mut[size[1]:]
            return f"let mut {k}: u64 = 0; while {k} < {r.randint(1, 3)} invariant {{ {k} <= 3 }} decreases 3 - {k} {{ {body} {k} = {k} + 1; }}"
        return ""

    body = "\n".join(stmt(1) for _ in range(r.randint(2, 7)))
    state = r.choice(["s", "s", f"S {{ f: {arr()}, g: {arr()}, n: {byte()} }}"])
    return SERVE + f"fn step(mut s: S, input: [u8]) -> (S, [u8]) {{\n{body}\n({state}, out({pick()})) }}\n"


if __name__ == "__main__":
    make = lambda seed: Gen(seed).program()
    if sys.argv[1] == "serve": make = serve; del sys.argv[1]
    folder, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    for seed in range(first, first + count):
        with open(f"{folder}/{seed}.troth", "w") as f: f.write(make(seed))
