#!/usr/bin/env python3
"""Random contracts in which the same few conditions come again and again, before and after the change.

    export NEW=. OLD=COPY_OF_THE_PARENT      each with target/release/troth and formal/.lake/build/bin/trothck
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/cases/conds.py run FIRST LAST
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/cases/conds.py prove FIRST LAST
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/cases/conds.py files FILE..
    python3 research/reviews/cases/conds.py show SEED

Each node is its text and a Python function, written from LANGUAGE_SPEC.md, so this is a second opinion on what a contract says.
`run`:   `req` of both checkers is the value here, and `ens` too, if no index that it needs is outside. The two core programs are the
         same after dropping every case whose conditions contradict each other, in any order.
`prove`: a function that is proved has no input here that breaks it, and each version proves the same functions.
`files`: other programs: core as above, the same functions are proved, and the same runs if there is a FILE.runs (`dump.rs`).
"""
import json, os, random, re, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

NEW, OLD = (os.path.abspath(os.environ.get(n, ".")) for n in ("NEW", "OLD"))
troth, trothck = (lambda d: d + "/target/release/troth"), (lambda d: d + "/formal/.lake/build/bin/trothck")
count = Counter()

PRELUDE = """enum E { A, B(i64), C(i64, bool) }
spec fn pick(c: bool, x: i64, y: i64) -> i64 { if c { x } else { y } }
spec fn v(e: E, x: i64, y: i64) -> i64 { match e { E::A => x, E::B(k) => if k < x { k } else { y }, E::C(k, b) => if b { k } else { x } } }
spec fn least(a: [i64], n: i64, x: i64, y: i64) -> i64 { if (forall k in 0..a.len(): a[k] < n) { x } else { y } }
spec fn at(a: [i64], k: i64, n: i64) -> i64 { if a[k] < n { k } else { n } }
spec fn every(a: [i64], n: i64) -> bool { forall k in 0..a.len(): at(a, k, n) < at(a, k, n + 1) + 1 && at(a, k, n) <= n + k }
spec fn turn(e: E, c: bool) -> E { match e { E::A => if c { E::B(1) } else { E::A }, E::B(k) => E::C(k, c), E::C(k, b) => if b { E::A } else { E::B(k) } } }
spec fn flip(c: bool) -> bool { if c { false } else { true } }
"""
PARAMS = "c: bool, d: bool, n: i64, m: i64, e: E, h: E, a: [i64]"


class Env(dict):
    outside = False

    def idx(self, a, i):
        if 0 <= i < len(a): return a[i]
        self.outside = True
        return 0


def V(e, x, y): return x if e[0] == "A" else (e[1] if e[1] < x else y) if e[0] == "B" else e[1] if e[2] else x
def TURN(e, c): return (("B", 1) if c else ("A",)) if e[0] == "A" else ("C", e[1], c) if e[0] == "B" else ("A",) if e[2] else ("B", e[1])
def ALL(env, lo, hi, p):
    # Every value is looked at, because that is what the condition for indices asks for.
    out = [p(env, k) for k in range(lo, hi)]
    return all(out)
def AT(env, a, k, n): return k if env.idx(a, k) < n else n
def EVERY(env, a, n):
    def one(env, k):
        return AT(env, a, k, n) < AT(env, a, k, n + 1) + 1 and AT(env, a, k, n) <= n + k
    return ALL(env, 0, len(a), one)
def LEAST(env, a, n, x, y): return x if ALL(env, 0, len(a), lambda env, k: env.idx(a, k) < n) else y


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.pool, self.bound, self.names = [], [], 0

    def var(self, x): return x, lambda env: env[x]

    def int(self, d):
        r = self.r
        k = r.random()
        if d <= 0 or k < 0.12:
            if r.random() < 0.25:
                n = r.randint(-1, 3)
                return (str(n) if n >= 0 else f"({n})"), lambda env: n
            return self.var(r.choice(["n", "m"] + self.bound * 2))
        if k < 0.30:
            (c, f), (x, g), (y, h) = self.cond(d - 1), self.int(d - 1), self.int(d - 1)
            if r.random() < 0.5: return f"(if {c} {{ {x} }} else {{ {y} }})", lambda env: g(env) if f(env) else h(env)
            # Arguments are always needed.
            def call(env):
                a, b, c = f(env), g(env), h(env)
                return b if a else c
            return f"pick({c}, {x}, {y})", call
        if k < 0.48:
            (e, f), (x, g), (y, h) = self.enum(d - 1), self.int(d - 1), self.int(d - 1)
            return f"v({e}, {x}, {y})", lambda env: V(f(env), g(env), h(env))
        if k < 0.60:
            (e, f), (x, g) = self.enum(d - 1), self.int(d - 1)
            y, h = self.int(d - 1)
            def value(env):
                z = f(env)
                return g(env) if z[0] == "A" else z[1] if z[0] == "B" else h(env)
            return f"(match {e} {{ E::A => {x}, E::B(q) => q, E::C(_, _) => {y} }})", value
        if k < 0.68:
            (n, f), (x, g), (y, h) = self.int(0), self.int(d - 1), self.int(d - 1)
            return f"least(a, {n}, {x}, {y})", lambda env: LEAST(env, env["a"], f(env), g(env), h(env))
        if k < 0.78:
            (i, f), (n, g) = self.int(0), self.int(d - 1)
            return f"at(a, {i}, {n})", lambda env: AT(env, env["a"], f(env), g(env))
        if k < 0.82:
            i, f = self.int(0)
            return f"a[{i}]", lambda env: env.idx(env["a"], f(env))
        (x, f), (y, g), op = self.int(d - 1), self.int(d - 1), r.choice("++-*")
        return f"({x} {op} {y})", {"+": lambda env: f(env) + g(env), "-": lambda env: f(env) - g(env), "*": lambda env: f(env) * g(env)}[op]

    def enum(self, d):
        if d > 0 and self.r.random() < 0.3:
            (e, f), (c, g) = self.enum(d - 1), self.cond(d - 1)
            return f"turn({e}, {c})", lambda env: TURN(f(env), g(env))
        return self.var(self.r.choice("eeh"))

    def cond(self, d):
        """Mostly one of a few."""
        pool = [p for p in self.pool if p[2] <= set(self.bound)]
        if pool and self.r.random() < 0.75: return self.r.choice(pool)[:2]
        t, f = self.bool(min(d, 2))
        self.pool.append((t, f, {b for b in self.bound if re.search(rf"\b{b}\b", t)}))
        return t, f

    def bool(self, d):
        r = self.r
        k = r.random()
        if d <= 0 or k < 0.10:
            if self.bound and r.random() < 0.5:
                (i, f), (x, g) = self.var(r.choice(self.bound)), self.int(0)
                return f"(a[{i}] < {x})", lambda env: env.idx(env["a"], f(env)) < g(env)
            if r.random() < 0.6: return self.var(r.choice("cd"))
            return "(n < m)", lambda env: env["n"] < env["m"]
        if k < 0.45:
            (x, f), (y, g), op = self.int(d - 1), self.int(d - 1), r.choice(["<", "<=", "==", "!="])
            o = {"<": int.__lt__, "<=": int.__le__, "==": int.__eq__, "!=": int.__ne__}[op]
            return f"({x} {op} {y})", lambda env: o(f(env), g(env))
        if k < 0.52:
            c, f = self.cond(d - 1)
            return (f"flip({c})", lambda env: not f(env)) if r.random() < 0.5 else (f"(!{c})", lambda env: not f(env))
        if k < 0.60:
            (c, f), (p, g), (q, h) = self.cond(d - 1), self.bool(d - 1), self.bool(d - 1)
            return f"(if {c} {{ {p} }} else {{ {q} }})", lambda env: g(env) if f(env) else h(env)
        if k < 0.64:
            (e, f), (h, g) = self.enum(d - 1), self.enum(d - 1)
            return f"({e} == {h})", lambda env: (lambda x, y: x == y)(f(env), g(env))
        if k < 0.68:
            n, f = self.int(0)
            return f"every(a, {n})", lambda env: EVERY(env, env["a"], f(env))
        if k < 0.80 and len(self.bound) < 3:
            self.names += 1
            x = f"k{self.names}"
            lo, hi = r.choice([0, 0, 0, -1]), r.choice(["a.len()", "a.len()", "2"])
            self.bound.append(x)
            p, f = self.bool(d - 1) if r.random() < 0.3 else self.compare(d - 1)
            self.bound.pop()
            def value(env):
                def one(env, i):
                    env[x] = i
                    return f(env)
                return ALL(env, lo, len(env["a"]) if hi != "2" else 2, one)
            return f"(forall {x} in {lo}..{hi}: {p})", value
        (p, f), (q, g), op = self.bool(d - 1), self.bool(d - 1), r.choice(["&&", "||", "==>"])
        return f"({p} {op} {q})", {"&&": lambda env: f(env) and g(env), "||": lambda env: f(env) or g(env), "==>": lambda env: not f(env) or g(env)}[op]

    def compare(self, d):
        (x, f), (y, g) = self.int(d), self.int(d)
        return f"({x} <= {y})", lambda env: f(env) <= g(env)


def program(seed):
    """The source, and for each function its `requires`, its `ensures` and its inputs."""
    g = Gen(seed)
    r, fns, src = g.r, [], PRELUDE
    for i in range(5):
        g.pool = []
        d = r.choice([1, 2, 2, 2, 3])
        p, f = g.bool(d) if r.random() < 0.4 else g.compare(d)
        k = r.random()
        if k < 0.3: q = g.bool(d)
        elif k < 0.5: q = (p, f)
        elif k < 0.7:
            (c, x) = g.cond(1)
            q = f"(if {c} {{ {p} }} else {{ {p} }})", (lambda f, x: lambda env: f(env) if x(env) else f(env))(f, x)
        elif k < 0.85:
            (t, x), (u, y) = g.int(d), g.cond(1)
            q = f"({t} <= (if {u} {{ {t} }} else {{ {t} + 1 }}))", (lambda x, y: lambda env: (lambda a, c: a <= (x(env) if c else x(env) + 1))(x(env), y(env)))(x, y)
        else: q = g.compare(d)
        if k >= 0.7 or r.random() < 0.3: p, f = "true", lambda env: True
        src += f"fn f{i}({PARAMS}) requires {{ {p} }} ensures {{ {q[0]} }} {{ }}\n"
        fns.append((f, q[1]))
    n = lambda: r.randint(-2, 3)
    e = lambda: r.choice([("A",), ("B", n()), ("C", n(), r.random() < 0.5)])
    inputs = [dict(c=r.random() < 0.5, d=r.random() < 0.5, n=n(), m=n(), e=e(), h=e(), a=[n() for _ in range(r.choice([0, 1, 2, 2, 3]))]) for _ in range(40)]
    return src, fns, inputs


def leaves(i):
    b = lambda x: str(int(x))
    e = lambda e: "0 0 0 0 0" if e[0] == "A" else f"1 0 {e[1]} 0 0" if e[0] == "B" else f"1 1 0 {e[1]} {b(e[2])}"
    return f"{b(i['c'])} {b(i['d'])} {i['n']} {i['m']} {e(i['e'])} {e(i['h'])} (arr{''.join(f' {x}' for x in i['a'])})"


def value(f, input):
    env = Env(input)
    return f(env), env.outside


def parse(text):
    stack = [[]]
    for t in re.findall(r"[()]|[^\s()]+", text):
        if t == "(": stack.append([])
        elif t == ")": stack[-2].append(tuple(stack.pop()))
        else: stack[-1].append(t)
    return stack[0]


def literal(p):
    sign = True
    while p[0] == "not": p, sign = p[1], not sign
    return clauses(p), sign


def clauses(p, guards=frozenset()):
    """A conjunction as a set of (conditions, claim) without the ones whose conditions contradict each other."""
    if isinstance(p, tuple):
        if p[0] == "and": return clauses(p[1], guards) | clauses(p[2], guards)
        if p[0] == "imp":
            q, sign = literal(p[1])
            return frozenset() if (q, not sign) in guards else clauses(p[2], guards | {(q, sign)})
        if p[0] == "not": p = ("not", literal(p[1]))
        elif p[0] == "or": p = ("or", clauses(p[1]), clauses(p[2]))
        elif p[0] == "all": p = ("all", p[1], p[2], clauses(p[3]))
    return frozenset([(guards, p)])


def forms(core):
    """What the core program is after that."""
    if isinstance(core, tuple) and core and core[0] in ("req", "ens"): return (core[0], clauses(core[1]))
    if isinstance(core, tuple) and core and core[0] == "prove": return ("prove", core[1], clauses(core[2]))
    return tuple(map(forms, core)) if isinstance(core, tuple) else core


def sh(*cmd, input=None, ck=None):
    env = {**os.environ, "TROTHCK": ck or "", "TROTH_MEMORY_MB": "1500", "TROTH_SECONDS": "60"}
    return subprocess.run(cmd, input=input, capture_output=True, text=True, env=env)


def compare_core(name, path, bad):
    new, old = (sh(trothck(d), "core", path) for d in (NEW, OLD))
    if new.returncode or old.returncode: return bad.append(f"{name}: core: {new.stderr[:200]} {old.stderr[:200]}")
    count["programs"] += 1
    if new.stdout == old.stdout: return
    count["programs with another core"] += 1
    if len(new.stdout) > len(old.stdout): bad.append(f"{name}: the new core is longer")
    if forms(parse(new.stdout)[0]) != forms(parse(old.stdout)[0]): bad.append(f"{name}: core differs in more than cases that can't happen")


def run(seed, dir):
    src, fns, inputs = program(seed)
    path, bad = f"{dir}/{seed}", []
    open(path + ".troth", "w").write(src)
    tree = sh(troth(NEW), "tree", path + ".troth")
    if tree.returncode:
        codes = set(re.findall(r"error\[([a-z-]+)\]", tree.stderr))
        count["refused " + " ".join(codes)] += 1
        return [] if codes == {"spec-too-large"} else [f"seed {seed}: {tree.stderr[:500]}"]
    open(path + ".tree", "w").write(tree.stdout)
    compare_core(f"seed {seed}", path + ".tree", bad)
    lines = "".join(f"(run {i} 10000 ({leaves(x)}))\n" for i in range(len(fns)) for x in inputs)
    outs = [sh(trothck(d), "run", path + ".tree", input=lines) for d in (NEW, OLD)]
    if any(o.returncode or o.stdout.count("\n") != len(fns) * len(inputs) for o in outs): return bad + [f"seed {seed}: run {outs[0].stderr[:200]}"]
    at = 0
    new, old = (o.stdout.splitlines() for o in outs)
    b = lambda x: str(bool(x)).lower()
    for i, (req, ens) in enumerate(fns):
        for x in inputs:
            (p, _), (q, outside) = value(req, x), value(ens, x)
            want = f"(done () (req {b(p)}) (ens {b(q and not outside)}))"
            count[f"req {b(p)}"] += 1; count[f"ens {b(q)}{' outside' if outside else ''}"] += 1
            if new[at] != want or old[at] != want: bad.append(f"seed {seed} f{i} {x}: I say {want}, new {new[at]}, old {old[at]}")
            at += 1
    if not bad: [os.remove(path + s) for s in (".troth", ".tree")]
    return bad


def prove(seed, dir):
    src, fns, inputs = program(seed)
    path, bad = f"{dir}/{seed}", []
    open(path + ".troth", "w").write(src)
    outs = [sh(troth(t), "prove", path + ".troth", "--json", ck=trothck(c)) for t, c in ((NEW, NEW), (OLD, OLD), (OLD, NEW))]
    if outs[0].returncode < 2 < outs[1].returncode + 1 and outs[0].stdout:
        count["no answer before, because of the limits"] += 1
        return []
    if any(o.returncode > 1 or not o.stdout for o in outs): return [f"seed {seed}: {[o.returncode for o in outs]} {outs[0].stderr[:200]} {outs[1].stderr[:200]}"]
    outs = [json.loads(o.stdout) for o in outs]
    if outs[0].get("status") == "rejected":
        count["refused"] += 1
        return []
    proved = [[f["status"] == "proved" for f in o["functions"]] for o in outs]
    # With the same obligations, the two readers have to give the same names to them, and the same messages.
    if outs[0] != outs[2]: bad.append(f"seed {seed}: another report from the new troth with the same trothck")
    for i, (req, ens) in enumerate(fns):
        broken = None
        for x in inputs:
            q, outside = value(ens, x)
            if value(req, x)[0] and not (q and not outside): broken = x
        count[f"proved {proved[0][i]:d}{proved[1][i]:d}, " + ("false" if broken else "no input breaks it")] += 1
        if broken and any(p[i] for p in proved): bad.append(f"seed {seed} f{i}: PROVED, but {broken} breaks it")
        if proved[0][i] < proved[1][i]: bad.append(f"seed {seed} f{i}: only proved before")
        if proved[0][i] > proved[1][i]: bad.append(f"seed {seed} f{i}: only proved now")
    if not bad: os.remove(path + ".troth")
    return bad


def files(path, dir):
    """For programs whose meaning isn't known here. PROVE=0 leaves out `troth prove`."""
    bad, tree = [], dir + "/" + re.sub(r"\W", "_", path) + ".tree"
    trees = [sh(troth(d), "tree", path) for d in (NEW, OLD)]
    if trees[0].stdout != trees[1].stdout or trees[0].stderr != trees[1].stderr: bad.append(f"{path}: another tree")
    if trees[0].returncode:
        count["refused by the front end"] += 1
        return bad
    open(tree, "w").write(trees[0].stdout)
    compare_core(path, tree, bad)
    runs = re.sub(r"\.troth$", ".runs", path)
    if os.path.exists(runs):
        new, old = (sh(trothck(d), "run", tree, input=open(runs).read()) for d in (NEW, OLD))
        count["runs"] += new.stdout.count("\n")
        if new.returncode or new.stdout != old.stdout: bad.append(f"{path}: other runs: {new.stderr[:200]}")
    if os.environ.get("PROVE") != "0":
        out = [sh(troth(d), "prove", path, "--json", ck=trothck(d)) for d in (NEW, OLD)]
        if any(o.returncode > 1 or not o.stdout for o in out): return bad + [f"{path}: prove {[(o.returncode, o.stderr[:150]) for o in out]}"]
        new, old = (json.loads(o.stdout) for o in out)
        if len(new["functions"]) != len(old["functions"]) or out[0].returncode != out[1].returncode: bad.append(f"{path}: other functions or exit code")
        for f, g in zip(new["functions"], old["functions"]):
            count[f"functions {f['status']}"] += 1
            count["obligations"] += len(f["obligations"]); count["obligations before"] += len(g["obligations"])
            if any(f[k] != g[k] for k in ("name", "status", "termination", "vacuous", "samples", "counterexample")): bad.append(f"{path} {f['name']}: {g['status']} -> {f['status']}, vacuous {g['vacuous']} -> {f['vacuous']}")
    os.remove(tree)
    return bad


if __name__ == "__main__":
    if sys.argv[1] == "show": sys.exit(print(program(int(sys.argv[2]))[0]))
    dir = tempfile.mkdtemp(prefix="conds")
    one = {"run": run, "prove": prove, "files": files}[sys.argv[1]]
    todo = sys.argv[2:] if one is files else range(int(sys.argv[2]), int(sys.argv[3]))
    with ThreadPoolExecutor(int(os.environ.get("THREADS", 6 if one is run else 2))) as pool:
        bad = [l for ls in pool.map(lambda s: one(s, dir), todo) for l in ls]
    for l in bad[:int(os.environ.get("SHOW", 10))]: print(l[:700])
    print(dict(sorted(count.items())), "bad", len(bad), "files in " + dir if bad else "")
    sys.exit(bool(bad))
