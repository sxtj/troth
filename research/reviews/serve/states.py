#!/usr/bin/env python3
"""Random programs with `start` and `step` that `troth` can prove, run by `troth serve` and as native programs on the same chunks.

    states.py TROTH DIR FIRST COUNT [THREADS]

The state has nested structs, tuples, enums and arrays. A step moves, swaps, copies, drops and changes their parts, keeps input in the
state and returns arrays from it. The output of each call ends with a hash of the whole new state. Both sides get the next chunk, of
at most 1,024 bytes, only when they have read the one before, so they see the same ones. Prints programs that differ or aren't proved.
"""
import array, fcntl, os, random, subprocess, sys, termios, threading, time

INTS = {"u8": 1, "u16": 1, "u32": 1, "u64": 1, "i8": 0, "i16": 0, "i32": 0, "i64": 0}


class Gen:
    def __init__(self, seed):
        self.r, self.n = random.Random(seed), 0
        self.structs, self.enums, self.elems = [], [], ["u8"] + self.r.sample([*INTS, "bool"], 2)

    def name(self, p):
        self.n += 1
        return f"{p}{self.n}"

    def ty(self, d):
        r, x = self.r, self.r.random()
        if d and x < .3: return ("tuple", tuple(self.ty(d - 1) for _ in range(r.randint(2, 3))))
        if d and x < .5 and self.structs: return ("struct", r.randrange(len(self.structs)))
        if d and x < .7 and self.enums: return ("enum", r.randrange(len(self.enums)))
        return ("arr", r.choice(self.elems)) if r.random() < .55 else r.choice([*INTS, "bool"])

    def show(self, t):
        if isinstance(t, str): return t
        k, x = t
        return f"[{x}]" if k == "arr" else "(" + ", ".join(map(self.show, x)) + ")" if k == "tuple" else {"struct": "S", "enum": "E"}[k] + str(x)

    def fields(self, t):
        return [(str(i), u) for i, u in enumerate(t[1])] if t[0] == "tuple" else self.structs[t[1]] if t[0] == "struct" else []

    def places(self, env, want=None):
        out, todo = [], [(v, t, m) for v, t, m in env]
        while todo:
            p, t, m = todo.pop()
            if want is None or t == want: out.append((p, t, m))
            if not isinstance(t, str): todo += [(f"{p}.{f}", u, m and t[0] == "struct") for f, u in self.fields(t)]
        return out

    def value(self, env, t, d=2):
        """An expression of type `t` that can't fault."""
        r, own = self.r, [p for p, _, _ in self.places(env, t)]
        if own and r.random() < (.6 if d else .9): return r.choice(own)
        if d and r.random() < .12: return f"(if {self.cond(env)} {{ {self.value(env, t, d - 1)} }} else {{ {self.value(env, t, d - 1)} }})"
        if t == "bool": return self.cond(env) if d else r.choice(["true", "false"])
        if isinstance(t, str):
            x = r.random()
            if own and x < .5: return f"(if {(p := r.choice(own))} < 100 {{ {p} + {r.randint(1, 9)} }} else {{ {r.randint(0, 9)} }})"
            lens = [p for p, u, _ in self.places(env) if u[0] == "arr"]
            if lens and x < .8: return f"(({r.choice(lens)}.len() % {r.randint(2, 120)}) as {t})"
            return str(r.randint(0, 99)) if INTS[t] or r.random() < .5 else f"(-{r.randint(1, 99)})"
        k, x = t
        if k == "arr":
            if d and r.random() < .25: return f"same_{x}({self.value(env, t, d - 1)})"
            if r.random() < .5: return f"[{self.value(env, x, 0)}; {r.choice([0, 1, 2, 3, 7, 40])}]"
            return "[" + ", ".join(self.value(env, x, 0) for _ in range(r.randint(1, 4))) + "]"
        if k == "tuple": return "(" + ", ".join(self.value(env, u, max(d - 1, 0)) for u in x) + ")"
        if k == "struct": return f"S{x} {{ " + ", ".join(f"{f}: {self.value(env, u, max(d - 1, 0))}" for f, u in self.structs[x]) + " }"
        v = r.randrange(len(self.enums[x]))
        return f"E{x}::V{v}" + ("(" + ", ".join(self.value(env, u, max(d - 1, 0)) for u in self.enums[x][v]) + ")" if self.enums[x][v] else "")

    def cond(self, env):
        r = self.r
        bools = [p for p, _, _ in self.places(env, "bool")]
        if bools and r.random() < .3: return r.choice(["", "!"]) + r.choice(bools)
        lens = [p for p, u, _ in self.places(env) if u[0] == "arr"]
        a = r.choice(lens) + ".len()" if lens else "3"
        return f"({a} {r.choice(['<', '>', '==', '!='])} {r.choice([0, 1, 2, 3, 40, 500])})"

    def stmt(self, env, d):
        r, x = self.r, self.r.random()
        mine = [(p, t) for p, t, m in self.places(env) if m]
        arrays = [(p, t) for p, t in mine if t[0] == "arr"]
        if x < .3: return "{0} = {1};".format((q := r.choice(mine))[0], self.value(env, q[1]))
        if x < .45 and len(arrays) > 1:
            a, t = r.choice(arrays)
            if same := [p for p, u in mine if u == t and p != a]: return f"swap_{t[1]}(&mut {a}, &mut {r.choice(same)});" if r.random() < .4 else \
                f"let {(v := self.name('t'))} = {a}; {a} = {(b := r.choice(same))}; {b} = {v};"
        if x < .6 and arrays:
            a, t = r.choice(arrays)
            i = r.choice([str(r.randint(0, 5)), f"{a}.len() / 2"])
            return f"if {i} < {a}.len() {{ {a}[{i}] = {self.value(env, t[1], 1)}; }}"
        if x < .7:
            t = self.ty(1); v = self.name("v"); e = self.value(env, t); env.append((v, t, True))
            return f"let mut {v}: {self.show(t)} = {e};"
        if x < .8 and d:
            i, (a, t) = self.name("i"), r.choice(arrays or [("out", ("arr", "u8"))])
            inner = self.block([(p, u, m and p != a.split(".")[0]) for p, u, m in env], d - 1, r.randint(0, 1))
            return f"let mut {i}: u64 = 0; while {i} < {a}.len() && {i} < 50 decreases 50 - {i} {{ if {i} < {a}.len() {{ {a}[{i}] = {self.value(env, t[1], 0)}; }} {inner} {i} = {i} + 1; }}"
        enums = [(p, t) for p, t, _ in self.places(env) if t[0] == "enum"]
        if x < .92 and d and enums:
            p, t = r.choice(enums)
            arms = []
            for v, tys in enumerate(self.enums[t[1]]):
                names = [self.name("m") for _ in tys]
                arms.append(f"E{t[1]}::V{v}" + (f"({', '.join('mut ' + n for n in names)})" if tys else "") + f" => {{ {self.block(env + [(n, u, True) for n, u in zip(names, tys)], d - 1, r.randint(0, 2))} }}")
            return f"match {p} {{ {' '.join(arms)} }}"
        if d: return f"if {self.cond(env)} {{ {self.block(env, d - 1, r.randint(1, 2))} }} else {{ {self.block(env, d - 1, r.randint(0, 2))} }}"
        return ""

    def block(self, env, d, size):
        env = list(env)
        return " ".join(self.stmt(env, d) for _ in range(size))

    def hash(self, t, p, h):
        """Statements that mix the value at `p` into the variable `h`."""
        mix = lambda e: f"{h} = ({h} * 31 + {e}) % 65521;"
        if t == "bool": return f"if {p} {{ {mix('1')} }} else {{ {mix('2')} }}"
        if isinstance(t, str): return mix(f"{p} as u64 % 1009") if INTS[t] else f"if {p} >= 0 {{ {mix(f'{p} as u64 % 1009')} }} else {{ {mix(f'2000 + ((0 - ({p} as i64 + 1)) as u64) % 1009')} }}"
        k, x = t
        if k == "arr": return f"{h} = hash_{x}({p}, {h});"
        if k != "enum": return " ".join(self.hash(u, f"{p}.{f}", h) for f, u in self.fields(t))
        arms = []
        for v, tys in enumerate(self.enums[x]):
            names = [self.name("h") for _ in tys]
            arms.append(f"E{x}::V{v}" + (f"({', '.join(names)})" if tys else "") + f" => {{ {mix(str(v))} {' '.join(self.hash(u, n, h) for n, u in zip(names, tys))} }}")
        return f"match {p} {{ {' '.join(arms)} }}"

    def program(self):
        r, out = self.r, []
        for i in range(r.randint(1, 2)):
            self.structs.append([(f"f{j}", self.ty(1)) for j in range(r.randint(1, 4))]) if i or r.random() < .9 else None
            self.enums.append([[self.ty(1) for _ in range(r.randint(0, 2))] for _ in range(r.randint(1, 4))])
        out += [f"struct S{i} {{ " + ", ".join(f"{f}: {self.show(t)}" for f, t in s) + " }" for i, s in enumerate(self.structs)]
        out += [f"enum E{i} {{ " + ", ".join(f"V{j}" + (f"({', '.join(map(self.show, t))})" if t else "") for j, t in enumerate(e)) + " }" for i, e in enumerate(self.enums)]
        for e in dict.fromkeys(self.elems):
            out.append(f"fn same_{e}(a: [{e}]) -> [{e}] {{ a }}")
            out.append(f"fn swap_{e}(a: &mut [{e}], b: &mut [{e}]) {{ let t = a; a = b; b = t; }}")
            out.append(f"fn hash_{e}(a: [{e}], g: u64) -> u64 requires {{ g < 65521 }} ensures {{ result < 65521 }} {{ let mut h = (g + a.len() % 65521) % 65521; let mut i: u64 = 0; "
                       f"while i < a.len() invariant {{ h < 65521 }} decreases a.len() - i {{ let x = a[i]; {self.hash(e, 'x', 'h')} i = i + 1; }} h }}")
        t = self.ty(3)
        while isinstance(t, str): t = self.ty(3)
        out.append(f"fn hash_state(s: {self.show(t)}) -> u64 ensures {{ result < 65521 }} {{ let mut h: u64 = 7; {self.hash(t, 's', 'h')} h }}")
        out.append(f"fn start() -> {self.show(t)} {{ {self.value([], t, 3)} }}")
        env = [("s", t, True), ("input", ("arr", "u8"), True), ("out", ("arr", "u8"), True)]
        body = " ".join(self.stmt(env, 2) for _ in range(r.randint(2, 8)))
        out.append(f"fn step(mut s: {self.show(t)}, mut input: [u8]) -> ({self.show(t)}, [u8]) {{ let mut out: [u8] = {self.value(env[:2], ('arr', 'u8'), 1)}; {body} "
                   f"if out.len() == 0 {{ out = [1; 3]; }} let h = hash_state(s); out[0] = (h % 256) as u8; if out.len() > 1 {{ out[1] = (h / 256) as u8; }} (s, out) }}")
        return "\n".join(out) + "\n"


def feed(command, chunks):
    """The exit code and the output. Waits until the program has read a chunk before it gets the next."""
    r, w = os.pipe()
    p = subprocess.Popen(command, stdin=r, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    got = []
    readers = [threading.Thread(target=lambda f=f: got.append((f is p.stdout, f.read()))) for f in (p.stdout, p.stderr)]
    for t in readers: t.start()
    left, end = array.array("i", [0]), time.time() + 60
    for c in chunks:
        os.write(w, c)
        while fcntl.ioctl(r, termios.FIONREAD, left) == 0 and left[0] and p.poll() is None and time.time() < end: time.sleep(.0002)
    os.close(w); os.close(r)
    for t in readers: t.join()
    return p.wait(), dict(got)[True], dict(got)[False][-300:]


def one(troth, folder, seed, count):
    source, exe = f"{folder}/{seed}.troth", f"{folder}/{seed}.exe"
    with open(source, "w") as f: f.write(Gen(seed).program())
    b = subprocess.run([troth, "build", source, exe], capture_output=True, text=True)
    if b.returncode: count["refused"] += 1; return print(seed, "refused:", [l for l in (b.stdout + b.stderr).splitlines() if "error" in l][:2], flush=True)
    r = random.Random(seed)
    for _ in range(3):
        chunks = [r.randbytes(r.choice([1, 1, 2, 3, 40, 41, 700, 1023, 1024])) for _ in range(r.randint(0, 12))]
        a, b = feed([troth, "serve", source], chunks), feed([exe], chunks)
        count["runs"] += 1; count["calls"] += len(chunks) + 1; count["bytes"] += len(a[1])
        if a != b or a[0] != 0: count["different"] += 1; print(seed, "DIFFERENT", a[0], b[0], len(a[1]), len(b[1]), a[2], b[2], flush=True)
    count["programs"] += 1; os.remove(exe)


if __name__ == "__main__":
    troth, folder, first, n = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    seeds, count = iter(range(first, first + n)), dict.fromkeys(["programs", "refused", "runs", "calls", "bytes", "different"], 0)
    lock = threading.Lock()
    def work():
        while True:
            with lock: seed = next(seeds, None)
            if seed is None: return
            one(troth, folder, seed, count)
    threads = [threading.Thread(target=work) for _ in range(int((sys.argv + ["4"])[5]))]
    for t in threads: t.start()
    for t in threads: t.join()
    print(count)
    sys.exit(count["different"] > 0)
