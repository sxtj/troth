#!/usr/bin/env python3
"""Random small programs with branches, and claims whose truth is known by running every input.

    [SIZE="2 4"] fuzz.py OUT SEED COUNT NAME=TROTH:TROTHCK..

Every program is a function of x: -2..=3 and b, c: bool, so there are 24 inputs, and this file has its own evaluator.
At one or two places of a program stands a claim. For each program there is one function where all claims are true and one
for each claim where that one is a near miss: false for an input that reaches it. Then `troth prove` runs with each
NAME, and this prints
  FALSE ACCEPTED   a false claim that the checker accepted. Always a bug.
  lost A > B       how many true programs A proves and B doesn't. If B is the first NAME, prints SHRINK of them, reduced.
"""
import json, os, random, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor

SIZE = [int(n) for n in os.environ.get("SIZE", "2 4").split()]  # statements on the outside
INPUTS = [(x, b, c) for x in range(-2, 4) for b in (0, 1) for c in (0, 1)]


class Return(Exception): pass


# Expressions are (text, function of the store).
def lit(n): return (str(n), lambda s: n)
def var(v): return (v, lambda s: s[v])


class Gen:
    def __init__(self, r): self.r, self.names = r, 0

    def fresh(self, p):
        self.names += 1
        return f"{p}{self.names}"

    def atom(self, sc):
        r = self.r
        return lit(r.randint(-2, 4)) if r.random() < .3 else var(r.choice(sc["i"]))

    def exp(self, sc):
        r, k = self.r, self.r.random()
        a, b = self.atom(sc), self.atom(sc)
        if k < .35: return a
        if k < .6: return (f"({a[0]} + {b[0]})", lambda s: a[1](s) + b[1](s))
        if k < .8: return (f"({a[0]} - {b[0]})", lambda s: a[1](s) - b[1](s))
        if k < .9 and "a" in sc: return (f"a[{(i := r.randint(0, 1))}]", lambda s: s["a"][i])
        n = r.randint(2, 3)
        return (f"({a[0]} * {n})", lambda s: a[1](s) * n)

    def cond(self, sc, d=0):
        r, k = self.r, self.r.random()
        if k < .05: return (("true", lambda s: 1) if r.random() < .5 else ("false", lambda s: 0))
        if k < .35: return var(r.choice(sc["b"]))
        if k < .5 and d < 2:
            p = self.cond(sc, d + 1)
            return (f"!({p[0]})", lambda s: int(not p[1](s)))
        if k < .65 and d < 2:
            p, q = self.cond(sc, d + 1), self.cond(sc, d + 1)
            if r.random() < .5: return (f"({p[0]} && {q[0]})", lambda s: int(p[1](s) and q[1](s)))
            return (f"({p[0]} || {q[0]})", lambda s: int(p[1](s) or q[1](s)))
        a, b = self.atom(sc), self.atom(sc)
        op, f = r.choice([("<", lambda u, v: u < v), ("<=", lambda u, v: u <= v), ("==", lambda u, v: u == v), ("!=", lambda u, v: u != v)])
        return (f"({a[0]} {op} {b[0]})", lambda s: int(f(a[1](s), b[1](s))))

    def block(self, sc, d, n):
        sc = {k: list(v) if isinstance(v, list) else v for k, v in sc.items()}
        out = []
        for _ in range(n):
            s = self.stmt(sc, d)
            out.append(s)
            if s[0] == "ret": break
        return out

    def stmt(self, sc, d):
        r, k = self.r, self.r.random()
        if k < .38 and d < 3:
            p = self.cond(sc)
            some = lambda: r.randint(0 if r.random() < .3 else 1, 2)
            return ("if", p, self.block(sc, d + 1, some()), self.block(sc, d + 1, some()))
        if k < .45 and d > 0: return ("ret",)
        if k < .49 and "a" in sc: return ("store", r.randint(0, 1), self.exp(sc))
        if k < .53: return ("setb", r.choice(sc["bm"]), self.cond(sc))
        if k < .61:
            v = self.fresh("l")
            s = ("let", v, self.exp(sc))
            sc["i"].append(v)
            return s
        if k < .68:
            f = r.choice(["inc", "abs"])
            return ("call", f, r.choice(sc["im"]), self.atom(sc))
        if k < .74 and d < 2:
            t, i = self.fresh("t"), self.fresh("i")
            inner = {**sc, "i": sc["i"] + [t, i]}
            p = self.cond(inner)
            early = self.cond(inner) if r.random() < .3 else None
            sc["i"].append(t)
            return ("loop", t, i, p, early)
        if k < .82: return ("sete", r.choice(["A", "B", "C"]), self.exp(sc), self.cond(sc))
        if k < .92 and d < 3:
            w, z = self.fresh("w"), self.fresh("z")
            b1 = self.block({**sc, "i": sc["i"] + [w]}, d + 1, r.randint(0, 2))
            b2 = self.block({**sc, "i": sc["i"] + [z]}, d + 1, r.randint(0, 2))
            b3 = self.block(sc, d + 1, r.randint(0, 1)) if r.random() < .5 else None
            return ("match", w, z, b1, b2, b3)
        return ("set", r.choice(sc["im"]), self.exp(sc))


def size(ss):
    n = 0
    for s in ss:
        n += 1
        for part in s[1:]:
            if isinstance(part, list): n += size(part)
    return n


def spots(ss, at=()):
    """Places for claims: before each statement, and at the end of a block that doesn't return."""
    for i, s in enumerate(ss):
        yield at + (i,)
        for j, part in enumerate(s):
            if isinstance(part, list): yield from spots(part, at + (i, j))
    if not ss or ss[-1][0] != "ret": yield at + (len(ss),)


def insert(ss, at, s):
    i, *rest = at
    if not rest: return ss[:i] + [s] + ss[i:]
    return ss[:i] + [ss[i][:rest[0]] + (insert(ss[i][rest[0]], rest[1:], s),) + ss[i][rest[0] + 1:]] + ss[i + 1:]


def run(ss, s, seen):
    for t in ss:
        k = t[0]
        if k == "if": run(t[2] if t[1][1](s) else t[3], s, seen)
        elif k == "ret": raise Return
        elif k == "store": s["a"] = [t[2][1](s) if i == t[1] else v for i, v in enumerate(s["a"])]
        elif k in ("setb", "set", "let"): s[t[1]] = t[2][1](s)
        elif k == "call": s[t[2]] = t[3][1](s) + 1 if t[1] == "inc" else abs(t[3][1](s))
        elif k == "loop":
            s[t[1]] = s[t[2]] = 0
            while s[t[2]] < 3:
                if t[4] and t[4][1](s): raise Return
                if t[3][1](s): s[t[1]] += 1
                s[t[2]] += 1
        elif k == "sete": s["e"] = (t[1], t[2][1](s) if t[1] != "A" else 0, t[3][1](s) if t[1] == "C" else 0)
        elif k == "match":
            v = s["e"]
            if v[0] == "B": inner(t[3], t[1], v[1], s, seen)
            elif v[0] == "C": inner(t[4], t[2], v[1], s, seen)
            elif t[5] is not None: run(t[5], s, seen)
        elif k == "claim": seen.setdefault(t[1], []).append(dict(s))


def inner(body, name, value, s, seen):
    s[name] = value
    run(body, s, seen)


def returns(ss):
    """Whether every path returns. The compiler refuses code after that, so `text` leaves it out."""
    return any(t[0] == "ret" or t[0] == "if" and returns(t[2]) and returns(t[3]) or
               t[0] == "match" and returns(t[3]) and returns(t[4]) and returns(t[5] or []) for t in ss)


def text(ss, claims, ind):
    ss = ss[:next((i for i in range(len(ss)) if returns(ss[:i + 1])), len(ss)) + 1]
    out, p = [], "    " * ind
    for t in ss:
        k = t[0]
        if k == "if":
            out += [f"{p}if {t[1][0]} {{", *text(t[2], claims, ind + 1)]
            if t[3]: out += [f"{p}}} else {{", *text(t[3], claims, ind + 1)]
            out.append(p + "}")
        elif k == "ret": out.append(p + "return;")
        elif k == "store": out.append(f"{p}a[{t[1]}] = {t[2][0]};")
        elif k in ("setb", "set"): out.append(f"{p}{t[1]} = {t[2][0]};")
        elif k == "let": out.append(f"{p}let {t[1]} = {t[2][0]} + 0;")
        elif k == "call": out.append(f"{p}{t[2]} = {t[1]}({t[3][0]});")
        elif k == "loop":
            T, I = t[1], t[2]
            early = f"if {t[4][0]} {{ return; }} " if t[4] else ""
            out += [f"{p}let mut {T}: i64 = 0; let mut {I}: i64 = 0;",
                    f"{p}while {I} < 3 invariant {{ 0 <= {T}, {T} <= {I}, {I} <= 3 }} decreases 3 - {I} {{ {early}if {t[3][0]} {{ {T} = {T} + 1; }} {I} = {I} + 1; }}"]
        elif k == "sete": out.append(p + {"A": "e = E::A;", "B": f"e = E::B({t[2][0]});", "C": f"e = E::C({t[2][0]}, {t[3][0]});"}[t[1]])
        elif k == "match":
            last = text(t[5], claims, ind + 2) if t[5] is not None else []
            out += [f"{p}match e {{", f"{p}    E::B({t[1]}) => {{", *text(t[3], claims, ind + 2), f"{p}    }}",
                    f"{p}    E::C({t[2]}, _) => {{", *text(t[4], claims, ind + 2), f"{p}    }}", f"{p}    E::A => {{", *last, p + "    }", p + "}"]
        elif k == "claim": out.append(f"{p}prove {claims[t[1]]}; // claim {t[1]}")
    return out


GUARDS = [("true", lambda s: 1), ("b", lambda s: s["b"]), ("!b", lambda s: not s["b"]), ("c", lambda s: s["c"]), ("x > 0", lambda s: s["x"] > 0),
          ("x <= 0", lambda s: s["x"] <= 0), ("b && c", lambda s: s["b"] and s["c"]), ("p", lambda s: s["p"]), ("y >= z", lambda s: s["y"] >= s["z"])]


def claim(r, states):
    """A true claim and a near miss."""
    if not states: return "false", None
    g, holds = r.choice(GUARDS)
    here = [s for s in states if holds(s)]
    if not here: return f"({g}) ==> false", f"!({g}) && false"
    kind = r.randrange(7)
    if kind == 4 and "NOMUL" not in os.environ:  # Needs a value of both variables at once.
        d = [s["y"] * s["z"] for s in here]
        if min(d) == max(d): return f"({g}) ==> y * z == {d[0]}", f"({g}) ==> y * z == {d[0] - 1}"
        return f"({g}) ==> y * z <= {max(d)}", f"({g}) ==> y * z < {max(d)}"
    if kind == 5:  # About all elements.
        m = max(max(s["a"]) for s in here)
        return f"({g}) ==> forall k in 0..a.len(): a[k] <= {m}", f"({g}) ==> forall k in 0..a.len(): a[k] < {m}"
    if kind == 6:  # The value for every x.
        by = {}
        for s in here: by.setdefault(s["x"], set()).add(s["y"])
        if all(len(v) == 1 for v in by.values()):
            t = [f"({g} && x == {x}) ==> y == {min(v)}" for x, v in by.items()]
            i = r.randrange(len(t))
            return " && ".join(f"({q})" for q in t), " && ".join(f"({q}{' + 1' if j == i else ''})" for j, q in enumerate(t))
    if kind == 0:  # What a boolean is.
        p = {s["p"] for s in here}
        if len(p) == 1:
            v = p.pop()
            return f"({g}) ==> {'p' if v else '!p'}", f"({g}) ==> {'!p' if v else 'p'}"
    if kind == 1:  # A linear fact between two variables that holds for all states.
        u, v = r.sample(["x", "y", "z"], 2)
        d = {s[u] - s[v] for s in here}
        return f"({g}) ==> {u} - {v} <= {max(d)}", f"({g}) ==> {u} - {v} <= {max(d) - 1}"
    v, get = r.choice([("y", lambda s: s["y"]), ("z", lambda s: s["z"]), ("a[0]", lambda s: s["a"][0]), ("a[1]", lambda s: s["a"][1])])
    d = [get(s) for s in here]
    if min(d) == max(d): return f"({g}) ==> {v} == {d[0]}", f"({g}) ==> {v} == {d[0] + 1}"
    if kind == 2: return f"({g}) ==> {v} >= {min(d)}", f"({g}) ==> {v} > {min(d)}"
    return f"({g}) ==> {v} <= {max(d)}", f"({g}) ==> {v} < {max(d)}"


HEAD = """enum E { A, B(i64), C(i64, bool) }
fn inc(v: i64) -> i64 requires { v < 1000000 } ensures { result == v + 1 } { v + 1 }
fn abs(v: i64) -> i64 requires { -1000000 < v, v < 1000000 } ensures { result == v || result == -v, result >= 0 } { if v < 0 { return -v; } v }
"""
START = ["    let mut y: i64 = 0; let mut z = x; let mut p = c; let mut a = [x, 1]; let mut e = E::A;"]


def program(r):
    g = Gen(r)
    sc = {"i": ["x", "y", "z"], "im": ["y", "z"], "b": ["b", "c", "p"], "bm": ["p"], "a": 1}
    body = g.block(sc, 0, r.randint(*SIZE))
    for n in range(r.randint(1, 2)):
        at = list(spots(body))
        # Mostly at the end, where the most is joined.
        body = insert(body, at[-1] if r.random() < .6 else r.choice(at), ("claim", n))
    seen = {}
    for x, b, c in INPUTS:
        s = {"x": x, "b": b, "c": c, "y": 0, "z": x, "p": c, "a": [x, 1], "e": ("A", 0, 0)}
        try: run(body, s, seen)
        except Return: pass
    k = max(j for j in range(3) if f"('claim', {j})" in repr([body])) + 1
    pairs = [claim(r, seen.get(j, [])) for j in range(k)]
    variants = [(True, [p[0] for p in pairs])]
    for j in range(k):
        variants.append((False, [p if i != j else q for i, (p, q) in enumerate(pairs)]) if pairs[j][1] else None)
    return size(body), body, [v for v in variants if v]


def smaller(ss):
    """Bodies with one statement less, or with a block in place of the statement around it."""
    for i, s in enumerate(ss):
        if s[0] != "claim": yield ss[:i] + ss[i + 1:]
        for j, part in enumerate(s):
            if isinstance(part, list):
                yield ss[:i] + part + ss[i + 1:]
                for q in smaller(part): yield ss[:i] + [s[:j] + (q,) + s[j + 1:]] + ss[i + 1:]


def function(name, body, claims):
    return [f"fn {name}(x: i64, b: bool, c: bool) requires {{ -2 <= x, x <= 3 }} {{", *START, *text(body, claims, 1), "}"]


def proves(cmd, body, claims, out):
    troth, checker = cmd.split(":")
    path = f"{out}/shrink.troth"
    open(path, "w").write("\n".join(HEAD.splitlines() + function("f", body, claims)) + "\n")
    return subprocess.run([troth, "prove", path], capture_output=True, env=ENV | {"TROTHCK": checker}).returncode == 0


def shrink(body, claims, a, b, out):
    """The smallest body found that `a` proves and `b` doesn't."""
    while True:
        for q in smaller(body):
            if "claim" in repr(q) and proves(a, q, claims, out) and not proves(b, q, claims, out):
                body = q
                break
        else: return body


ENV = {"TROTH_MEMORY_MB": "700", "TROTH_SECONDS": "10"} | os.environ


def main():
    out, seed, count, *tools = sys.argv[1:]
    os.makedirs(out, exist_ok=True)
    r = random.Random(int(seed))
    fns, files, per = [], [], int(os.environ.get("PER", 25))
    for _ in range(int(count)):
        n, body, variants = program(r)
        for truth, claims in variants: fns.append((n, truth, body, claims))
    for i in range(0, len(fns), per):
        lines, part = HEAD.splitlines(), fns[i:i + per]
        meta = []
        for j, (n, truth, body, claims) in enumerate(part):
            t = function(f"f{j}", body, claims)
            lines += t
            meta.append((n, truth, f"f{j}", "\n".join(t), body, claims))
        path = f"{out}/s{seed}_{i // per}.troth"
        open(path, "w").write("\n".join(lines) + "\n")
        files.append((path, meta))
    print(f"seed {seed}: {len(fns)} functions, {sum(f[1] for f in fns)} true, {len(files)} files")
    proved = {}
    for tool in tools:
        name, cmd = tool.split("=")
        troth, checker = cmd.split(":")
        start = time.time()

        def prove(job):
            path, meta = job
            p = subprocess.run([troth, "prove", path, "--json"], capture_output=True, text=True, env=ENV | {"TROTHCK": checker})
            if "schema" not in p.stdout: return [(path, m, None, p.stdout[:300] + p.stderr[:300]) for m in meta]
            fs = {f["name"]: f for f in json.loads(p.stdout)["functions"]}
            return [(path, m, fs[m[2]]["status"] == "proved", "") for m in meta]
        with ThreadPoolExecutor(2) as pool: rows = [x for rs in pool.map(prove, files) for x in rs]
        errors = [x for x in rows if x[2] is None]
        for x in errors[:1]: print("ERROR", x[0], x[3])
        proved[name] = {(x[0], x[1][2]) for x in rows if x[2]}
        true = [x for x in rows if x[1][1]]
        wrong = [x for x in rows if x[2] and not x[1][1]]
        print(f"{name}: {len(errors)} errors, proves {sum(bool(x[2]) for x in true)} of {len(true)} true, {len(wrong)} of {len(rows) - len(true)} false, {time.time() - start:.1f} s")
        for x in wrong[:5]: print("FALSE ACCEPTED", x[0], x[1][3], sep="\n")
    cmds = dict(tool.split("=") for tool in tools)
    for a in proved:
        for b in proved:
            lost = [m for path, meta in files for m in meta if m[1] and (path, m[2]) in proved[a] - proved[b]]
            if lost: print(f"lost {a} > {b}: {len(lost)}")
            if b != tools[0].split("=")[0]: continue
            for m in sorted(lost, key=lambda m: m[0])[:int(os.environ.get("SHRINK", 3))]:
                print(*text(shrink(m[4], m[5], cmds[a], cmds[b], out), m[5], 1), "--", sep="\n")


main()
