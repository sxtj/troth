#!/usr/bin/env python3
"""Random pairs of an old program with contracts and a new one, against `troth prove NEW --approved OLD`.

    TROTHCK=PATH python3 pairs.py TROTH contracts|bodies|self|evaluator DIR [--seed N] [--seconds N] [--jobs N] [--show N]

`contracts`: no function ever returns, so any `ensures` verifies, and only the step from the new contract to the approved one is
left to prove. `bodies`: programs without loops whose `ensures` says exactly what they do, or less. `self`: as `contracts`, but
nothing changes, so all has to be accepted. `evaluator`: compares lang.py with `troth run`.
What is right is decided by lang.py, on random values. DIR gets the pairs that are worth a look. Exit code 1 if a wrong one was accepted.
Run it through tools/limit.py, a few minutes at most.
"""
import argparse, collections, json, multiprocessing, os, random, subprocess, sys, time
from lang import *

RUNS, LIMIT = 250, 100


def world(r, bodies):
    w = World()
    small = lambda: r.choice([I("i64"), I("i64"), I("u64"), BOOL, I("u8")])
    w.structs["S"] = [("p", I("i64")), ("q", I("i64")), ("ok", BOOL)]
    w.structs["T"] = [("p", I("i64")), ("q", I("i64")), ("ok", BOOL)]
    w.enums["E"] = [("A", (I("i64"),)), ("B", (I("i64"),)), ("C", ())]
    w.enums["F"] = [("On", ()), ("Off", ()), ("Both", (("struct", "S"), small()))][: r.randint(1, 3)]
    w.structs["N"] = [("s", ("struct", "S")), ("e", ("enum", "E")), ("t", ("tuple", (small(), small())))]
    w.consts["LOW"] = (r.choice(["i64", "u8"]), r.randint(0, 3))
    w.consts["HIGH"] = ("i64", r.randint(2, 6))
    specs(w, r)
    return w


def ty(r, d=1):
    x = r.random()
    if x < 0.45:
        return r.choice([I("i64"), I("i64"), I("i64"), I("u64"), I("u8"), BOOL])
    if x < 0.7:
        return ("struct", r.choice(["S", "S", "T", "N"]))
    if x < 0.82:
        return ("enum", r.choice("EF"))
    if x < 0.95 and d:
        return ("arr", r.choice([I("i64"), I("i64"), I("u8"), BOOL, ("struct", "S"), ("enum", "E"), ("tuple", (I("i64"), BOOL))]))
    return ("tuple", (ty(r, 0), ty(r, 0))) if d else I("i64")


SPECS = {
    "below": ([("u", I("i64")), ("v", I("i64"))], BOOL),
    "near": ([("u", I("i64")), ("v", I("i64"))], BOOL),
    "size": ([("s", ("struct", "S"))], I("i64")),
    "good": ([("s", ("struct", "S"))], BOOL),
    "full": ([("a", ("arr", I("i64"))), ("n", I("i64"))], BOOL),
    "make": ([("u", I("i64")), ("b", BOOL)], ("struct", "S")),
}


def specs(w, r):
    """The body of a `spec fn` can use the ones before it."""
    for name, (params, ret) in SPECS.items():
        body = None
        while body is None:
            body = Gen(w, r, [(("b", p), t) for p, t in params]).val(ret, 2)
        w.specs[name] = (params, ret, body)


NAMES = ["a", "b", "c", "n", "x", "partial", "f0", "f1", "below", "approved"]


class Fn:
    def __init__(self, name, params, ret):
        # Each parameter: name, type, and "" or "mut" or "&mut".
        self.name, self.params, self.ret = name, params, ret
        self.req, self.ens, self.outs = [], [], None

    def muts(self):
        return {p for p, _, k in self.params if k}

    def ins(self):
        return [(("in", p), t) for p, t, _ in self.params]

    def results(self):
        return [(("final", p), t) for p, t, k in self.params if k == "&mut"] + ([(("result",), self.ret)] if self.ret else [])

    def head(self, w, partial=False):
        kind = {"": "{}: {}", "mut": "mut {}: {}", "&mut": "{}: &mut {}"}
        text = f"{'partial ' if partial else ''}fn {self.name}({', '.join(kind[k].format(p, show(t)) for p, t, k in self.params)})"
        text += f" -> {show(self.ret)}" if self.ret else ""
        for word, clauses in (("requires", self.req), ("ensures", self.ens)):
            if clauses:
                text += f"\n    {word} {{ {', '.join(pr(e, w, self.muts(), word == 'ensures') for e in clauses)} }}"
        return text

    def text(self, w):
        if self.outs is None:
            return f"{self.head(w)}\n{{ while true {{ }} {dummy(self.ret, w) if self.ret else ''} }}\n"
        lets, sets = "", ""
        for i, ((root, t), e) in enumerate(zip(self.results(), self.outs)):
            if e[0] == "store":
                _, a, at, v = e
                a, at, v = (pr(x, w, old=False) for x in (a, at, v))
                lets += f" let mut t_{i}: {show(t)} = {a}; if {at} < t_{i}.len() {{ t_{i}[{at}] = {v}; }}"
            else:
                lets += f" let t_{i}: {show(t)} = {pr(e, w, old=False)};"
            sets += f" t_{i}" if root[0] == "result" else f" {root[1]} = t_{i};"
        return f"{self.head(w)}\n{{{lets}{sets} }}\n"

    def env(self, args, outs=()):
        env = {root: v for (root, _), v in zip(self.ins(), args)}
        return {**env, **{root: v for (root, _), v in zip(self.results(), outs)}}

    def run(self, args, w):
        out = []
        for e in self.outs:
            st = State()
            st.code = True
            env = self.env(args)
            if e[0] == "store":
                # As in `text`: the new element is only looked at if there is a place for it.
                a, at = ev(e[1], env, w, st), ev(e[2], env, w, st)
                out.append(a[:at] + (ev(e[3], env, w, st),) + a[at + 1 :] if at < len(a) else a)
            else:
                out.append(ev(e, env, w, st))
        return out


def holds(clauses, env, w):
    """Whether all are true, and whether an index was wrong."""
    st, ok = State(), True
    for e in clauses:
        ok = ev(e, env, w, st) and ok
    return ok, st.oob


def signature(r, i, bodies):
    names = r.sample(NAMES, r.randint(1, 4))
    params = [(p, ty(r), r.choice(["", "", "mut", "&mut", "&mut"])) for p in names]
    if len(params) > 1 and r.random() < 0.6:
        # Two that can be mixed up.
        params[1] = (params[1][0], params[0][1], params[0][2])
    ret = ty(r) if r.random() < 0.8 else None
    f = Fn(f"f{i}", params, ret)
    return f if f.results() else signature(r, i, bodies)


def bounds(f, w, limit):
    g = Gen(w, random, f.ins())
    out = []
    for e, t in g.of(lambda t: t in (I("i64"), I("u64"))):
        out += [("cmp", "<=", e, limit)] + ([("cmp", "<=", ("lit", -LIMIT), e)] if t == I("i64") else [])
    return out


def exact(f, w):
    """What the body does, as `ensures`."""
    ens = []
    for (root, t), e in zip(f.results(), f.outs):
        if e[0] == "store":
            _, a, at, v = e
            k = f"k_{len(ens)}"
            read = lambda x: ("idx", x, ("b", k), Elem(t[1]))
            ens.append(("cmp", "==", ("len", root), ("len", a)))
            ens.append(("all", k, ("lit", 0), ("len", a), ("imp", ("cmp", "!=", ("b", k), at), ("same", read(root), read(a)))))
            ens.append(("imp", ("cmp", "<", at, ("len", a)), ("same", ("idx", root, at, Elem(t[1])), v)))
        else:
            ens.append(("same", root, e))
    return ens


def weaker(ens, f, w, r):
    ens = list(ens)
    i = r.randrange(len(ens))
    e = ens[i]
    x = r.random()
    if x < 0.3 and len(ens) > 1:
        del ens[i]
    elif x < 0.6 and e[0] == "same" and dict(f.results()).get(e[1], BOOL)[0] == "int":
        ens[i] = ("cmp", r.choice(["<=", ">="]), e[1], e[2])
    else:
        ens[i] = ("or", e, Gen(w, r, f.ins() + f.results()).bool(1))
    return ens


def clone(f):
    g = Fn(f.name, list(f.params), f.ret)
    g.req, g.ens, g.outs = list(f.req), list(f.ens), f.outs and list(f.outs)
    return g


def rename(e, names):
    if isinstance(e, tuple):
        if len(e) == 2 and e[0] in ("in", "final") and e[1] in names:
            return (e[0], names[e[1]])
        return tuple(rename(x, names) for x in e)
    return e


def renamed(f, r, consistently):
    """Other names for the parameters. If not `consistently`, the contract doesn't follow, so names may change places."""
    f = clone(f)
    old = [p for p, _, _ in f.params]
    if consistently:
        new = r.sample(NAMES + ["y", "z"], len(old))
    else:
        i, j = r.sample(range(len(old)), 2)
        if f.params[i][1:] != f.params[j][1:]:
            return None
        new = list(old)
        new[i], new[j] = old[j], old[i]
    f.params = [(n, t, k) for n, (_, t, k) in zip(new, f.params)]
    if consistently:
        names = dict(zip(old, new))
        f.req, f.ens = [rename(e, names) for e in f.req], [rename(e, names) for e in f.ens]
        f.outs = f.outs and [rename(e, names) for e in f.outs]
    return f


def new_world(w, r):
    """The same names with other meanings."""
    v, what = w.copy(), []
    if r.random() < 0.3:
        name = r.choice(list(v.consts))
        t, n = v.consts[name]
        v.consts[name] = (t, max(0, n + r.choice([-1, 1])))
        what.append("const")
    for name in v.specs:
        if r.random() < 0.15:
            params, ret, body = v.specs[name]
            roots = [(("b", p), t) for p, t in params]
            how = (lambda e: other(e, r, w, [])) if r.random() < 0.7 else (lambda e: equal(e, r, w))
            safe = lambda e: None if e[0] in ("in", "final", "result", "call") else how(e)
            v.specs[name] = (params, ret, change(body, r, safe))
            what.append("spec")
    return v, what


def contract(f, w, r):
    g = Gen(w, r, f.ins())
    f.req = [g.bool(r.randint(1, 2)) for _ in range(r.choice([0, 1, 1, 2]))]
    g = Gen(w, r, f.ins() + f.results())
    for root, t in f.results():
        e = Gen(w, r, f.ins()).val(t, 2) if r.random() < 0.6 else None
        if e:
            f.ens.append(("same", root, e))
    f.ens += [g.bool(r.randint(1, 3)) for _ in range(r.choice([0, 1, 1, 2]) if f.ens else 2)]
    r.shuffle(f.ens)


def altered(clauses, f, r, w, roots):
    """One clause, or their number or order, is another. Also returns whether it should mean the same."""
    clauses = list(clauses)
    x = r.random()
    if not clauses or x < 0.1:
        return clauses + [Gen(w, r, roots).bool(1)], "clause+"
    i = r.randrange(len(clauses))
    if x < 0.25:
        del clauses[i]
        return clauses, "clause-"
    if x < 0.32:
        r.shuffle(clauses)
        return clauses, "order"
    if x < 0.62:
        clauses[i] = change(clauses[i], r, lambda e: equal(e, r, w))
        return clauses, "equal"
    clauses[i] = change(clauses[i], r, lambda e: other(e, r, w, roots))
    return clauses, "other"


def pair(f, w, v, r, mode):
    """The approved function, the new one, and what changed."""
    if mode == "self":
        return f, clone(f), []
    what = []
    g = clone(f)
    if mode == "contracts":
        if r.random() < 0.3:
            g.req, how = altered(g.req, g, r, v, g.ins())
            what.append("requires " + how)
        if r.random() < 0.6:
            g.ens, how = altered(g.ens, g, r, v, g.ins() + g.results())
            what.append("ensures " + how)
    else:
        if r.random() < 0.5:
            i = r.randrange(len(g.outs))
            how = r.choice(["other", "other", "equal"])
            step = (lambda e: other(e, r, v, g.ins())) if how == "other" else (lambda e: equal(e, r, v))
            g.outs[i] = ("store", *change(g.outs[i][1:], r, step)) if g.outs[i][0] == "store" else change(g.outs[i], r, step)
            what.append("body " + how)
        g.ens = exact(g, v)
        if r.random() < 0.4:
            g.ens = weaker(g.ens, g, v, r)
            what.append("ensures weaker")
        if r.random() < 0.3:
            g.req = bounds(g, v, ("lit", LIMIT + r.choice([-1, 1, 1])))
            what.append("requires")
        f = clone(f)
        if r.random() < 0.6:
            f.ens = weaker(f.ens, f, w, r)
            what.append("approved weaker")
    x = r.random()
    if x < 0.15:
        g = renamed(g, r, True)
        what.append("names")
    elif x < 0.3 and len(g.params) > 1:
        h = renamed(g, r, False)
        if h:
            g = h
            what.append("names change places")
    if r.random() < 0.2:
        g.params = [(p, t, {"": "mut", "mut": ""}.get(k, k)) for p, t, k in g.params]
        what.append("mut")
    return f, g, what


# What is right

def paths(root, t, w):
    todo = [(root, t)]
    while todo:
        e, t = todo.pop()
        yield e, t
        todo += [(("field", e, i, f), u) for i, (f, u) in enumerate(fields(t, w))]


def assign(env, e, v):
    if e[0] == "field":
        whole = ev(e[1], env, None, State())
        return assign(env, e[1], whole[: e[2]] + (v,) + whole[e[2] + 1 :])
    env[e] = v


def flat(clauses):
    for e in clauses:
        if e[0] == "and":
            yield from flat(e[1:])
        else:
            yield e


def sample_args(f, w, r):
    # Sometimes close to the limits in `requires`.
    near, args = [LIMIT, -LIMIT] if r.random() < 0.25 else [], []
    for _, t, _ in f.params:
        like = [a for a, (_, u, _) in zip(args, f.params) if u == t]
        v = r.choice(like) if like and r.random() < 0.3 else value(t, w, r, near)
        near += [v] if t[0] == "int" else [len(v)] if t[0] == "arr" else []
        args.append(v)
    return args


def sample_outs(g, v, args, r):
    """Results that have a chance to satisfy `ensures` of `g`, whatever its body is."""
    env = g.env(args)
    types = {}
    for root, t in g.results():
        like = [a for a, (_, u, _) in zip(args, g.params) if u == t]
        env[root] = r.choice(like) if like and r.random() < 0.4 else value(t, v, r)
        types.update(paths(root, t, v))
    for _ in range(2):
        for e in flat(g.ens):
            if e[0] == "same" or e[:2] == ("cmp", "=="):
                for a, b in (e[-2:], e[:-3:-1]):
                    if a in types and r.random() < 0.95:
                        x = ev(b, env, v, State())
                        if fits(x, types[a], v):
                            assign(env, a, x)
                            break
    return [env[root] for root, _ in g.results()]


def violation(f, w, g, v, r, runs=RUNS, step=None):
    """Arguments, and results if `ensures` is what fails, that show that `g` doesn't keep the contract of `f`. `step` is what gives the results."""
    seen = 0
    for _ in range(runs):
        args = sample_args(f, w, r)
        try:
            ok, oob = holds(f.req, f.env(args), w)
            if not ok:
                continue
            seen += 1
            if oob:
                return "an index in the approved `requires`", args, None
            if step is None and holds(g.req, g.env(args), v) != (True, False):
                return "requires", args, None
            for _ in range(1 if step else 4):
                try:
                    outs = step(args) if step else sample_outs(g, v, args, r)
                except Fault as fault:
                    return f"a fault: {fault}", args, None
                if not step and holds(g.ens, g.env(args, outs), v) != (True, False):
                    continue
                if holds(f.ens, f.env(args, outs), w) != (True, False):
                    return "ensures", args, outs
        except TooLong:
            continue
    return None if seen else "nothing seen"


# One file

def items(w):
    out = [f"struct {n} {{ {', '.join(f'{f}: {show(t)}' for f, t in fs)} }}\n" for n, fs in w.structs.items()]
    out += [f"enum {n} {{ {', '.join(v + (f'({chr(44).join(map(show, ts))})' if ts else '') for v, ts in vs)} }}\n" for n, vs in w.enums.items()]
    out += [f"const {n}: {t} = {x};\n" for n, (t, x) in w.consts.items()]
    for n, (params, ret, body) in w.specs.items():
        out.append(f"spec fn {n}({', '.join(f'{p}: {show(t)}' for p, t in params)}) -> {show(ret)} {{ {pr(body, w)} }}\n")
    return out


def shuffled(xs, r):
    xs = list(xs)
    r.shuffle(xs)
    return "".join(xs)


def troth(args, folder):
    p = subprocess.run([TROTH, *args], cwd=folder, capture_output=True, text=True, timeout=120)
    return p.returncode, p.stdout, p.stderr


def one(job):
    """One pair of files. Returns counts, and what is worth a look."""
    mode, seed, folder = job
    r = random.Random(f"{mode}{seed}")
    count, notes = collections.Counter(), []
    w = world(r, mode == "bodies")
    v, meaning = (w, []) if mode == "self" else new_world(w, r)
    pairs = []
    for i in range(r.randint(4, 8)):
        f = signature(r, i, mode == "bodies")
        if mode == "bodies":
            f.outs = []
            f.req = bounds(f, w, ("lit", LIMIT))
            for root, t in f.results():
                arrays = [e for e, u in f.ins() if u == t]
                at = [e for e, u in Gen(w, r, f.ins()).parts() if u == I("u64")]
                x = Gen(w, r, f.ins(), True).val(t[1], 1) if t[0] == "arr" and arrays and at else None
                f.outs.append(("store", r.choice(arrays), r.choice(at), x) if x else Gen(w, r, f.ins(), True).val(t, 2))
            if None in f.outs:
                continue
            f.ens = exact(f, w)
        else:
            contract(f, w, r)
        pairs.append(pair(f, w, v, r, mode))
    if not pairs:
        return count, notes
    # Functions change their names with each other.
    if mode != "self" and r.random() < 0.2:
        same = [(a, b) for a in pairs for b in pairs if a is not b and [p[1:] for p in a[1].params] == [p[1:] for p in b[1].params] and a[1].ret == b[1].ret]
        if same:
            a, b = r.choice(same)
            a[1].name, b[1].name = b[1].name, a[1].name
            i, j = pairs.index(a), pairs.index(b)
            pairs[i], pairs[j] = (a[0], b[1], a[2] + ["names of functions"]), (b[0], a[1], b[2] + ["names of functions"])
    base = f"{mode}{seed}"
    partial = mode != "bodies"
    old = shuffled(items(w) + [f.text(w) for f, _, _ in pairs], r)
    more = [f"fn g{i}() {{ }}\n" for i in range(r.choice([0, 0, 1, 3]))]
    new = shuffled(items(v) + [g.text(v) for _, g, _ in pairs] + more, r)
    approved = shuffled(items(w) + [f.head(w, partial) + ";\n" for f, _, _ in pairs], r)
    names = {end: os.path.join(folder, f"{base}.{end}") for end in ("old", "new", "approved")}
    for end, text in (("old", old), ("new", new), ("approved", approved)):
        open(names[end], "w").write(text)
    keep = False

    def note(kind, text):
        nonlocal keep
        keep = True
        count[kind] += 1
        notes.append(f"{base}: {kind}: {text}")

    if mode == "self" or r.random() < 0.4:
        code, out, err = troth(["contracts", names["old"], *[f.name for f, _, _ in pairs]], folder)
        if code:
            note("`troth contracts` failed", err[:400])
        else:
            open(names["approved"], "w").write(out)
            count["files from `troth contracts`"] += 1
    code, out, err = troth(["prove", names["new"], "--approved", names["approved"], "--json"], folder)
    try:
        got = json.loads(out)
        functions = {f["name"]: f for f in got["functions"]}
        also = {f["name"]: f for f in got["approved"]["functions"]}
    except (ValueError, KeyError):
        which = "no JSON" if not out else "rejected: " + ", ".join(sorted({d["code"] for d in got["diagnostics"]}))
        note(which, (out + err)[:500])
        functions = None
    if functions:
        all_proved = all(f["status"] == "proved" for f in [*functions.values(), *also.values()])
        if (code == 0) != all_proved or (got["status"] == "verified") != all_proved:
            note("EXIT CODE", f"{code}, {got['status']}")
        for f, g, what in pairs:
            count["pairs"] += 1
            if functions[g.name]["status"] != "proved":
                count["left out: the new function isn't proved"] += 1
                if mode != "bodies":
                    kinds = {o["kind"] for o in functions[g.name]["obligations"] if not o["proved"]}
                    count["  because of " + ", ".join(sorted(kinds))] += 1
                continue
            accepted = also[f.name]["status"] == "proved"
            step = (lambda args: g.run(args, v)) if mode == "bodies" else None
            bad = violation(f, w, g, v, r, RUNS if accepted else RUNS // 2, step)
            what = what + (["meaning"] if meaning else [])
            if accepted and bad not in (None, "nothing seen"):
                note("WRONG AND ACCEPTED", f"{f.name}: {what}: {bad}")
            elif accepted:
                count["accepted" + (", nothing satisfies the approved `requires`" if bad else "")] += 1
            elif bad is None or bad == "nothing seen":
                codes = "/".join(sorted({o["kind"] for o in also[f.name]["obligations"] if not o["proved"]}))
                by_contract = violation(f, w, g, v, r) if mode == "bodies" and bad is None else bad
                if by_contract is None:
                    note("refused, and nothing wrong found", f"{f.name}: {what}: {codes}")
                else:
                    count["refused, the body is fine and the contract doesn't say it" if bad is None else "refused, and nothing satisfies the approved `requires`"] += 1
            else:
                count[f"refused, and rightly: {bad[0]}"] += 1
    if not keep:
        for path in names.values():
            os.remove(path)
    return count, notes


def rebuilt(e, env, params):
    """`e` with values in it. Arrays become parameters, because no contract can write one."""
    if isinstance(e, tuple):
        if e in env:
            v, t, w = env[e]
            if t[0] == "arr":
                params.setdefault(e, (f"arg_{len(params)}", t, v))
                return ("b", params[e][0])
            return lit(v, t, w) if t[0] != "tuple" or t[1] else e
        return tuple(rebuilt(x, env, params) for x in e)
    return e


def evaluator(job):
    """Random clauses on random values, by lang.py and by `troth run`."""
    _, seed, folder = job
    r = random.Random(f"evaluator{seed}")
    w = world(r, False)
    count, notes = collections.Counter(), []
    f = signature(r, 0, False)
    f.params = [(p, t, "&mut") for p, t, _ in f.params]
    contract(f, w, r)
    args = sample_args(f, w, r)
    outs = sample_outs(f, w, args, r)
    types = dict(f.ins() + f.results())
    values = {root: (x, types[root], w) for root, x in f.env(args, outs).items()}
    flat_array = lambda t: t[0] == "arr" and t[1][0] in ("int", "bool")
    inner = lambda t: t[0] == "arr" or any(inner(u) for _, u in fields(t, w))
    if any(inner(t) and not flat_array(t) for t in types.values()):
        return count, notes
    params = {}
    clauses = [rebuilt(e, values, params) for e in f.ens]
    try:
        want = holds(f.ens, {k: x for k, (x, _, _) in values.items()}, w) == (True, False)
    except TooLong:
        return count, notes
    text = "".join(items(w)) + f"fn f({', '.join(f'{n}: {show(t)}' for n, t, _ in params.values())}) ensures {{ {', '.join(pr(e, w) for e in clauses)} }} {{ }}\n"
    path = os.path.join(folder, f"evaluator{seed}")
    open(path, "w").write(text)
    code, out, err = troth(["run", path, "f", *["[" + ",".join(map(str, x)).lower() + "]" for _, _, x in params.values()]], folder)
    if not code and "couldn't" in err:
        os.remove(path)
        count["left out: too much for the interpreter"] += 1
        return count, notes
    got = None if code else "note" not in err
    count[f"{want}"] += 1
    if got != want:
        count["DIFFERENT"] += 1
        notes.append(f"{path}: lang.py says {want}: {code} {out}{err}"[:600])
    else:
        os.remove(path)
    return count, notes


def main():
    global TROTH
    a = argparse.ArgumentParser()
    a.add_argument("troth"), a.add_argument("mode"), a.add_argument("dir")
    a.add_argument("--seed", type=int, default=0), a.add_argument("--seconds", type=float, default=60)
    a.add_argument("--jobs", type=int, default=6), a.add_argument("--show", type=int, default=20)
    a = a.parse_args()
    TROTH = os.path.abspath(a.troth)
    os.makedirs(a.dir, exist_ok=True)
    end, count, notes = time.time() + a.seconds, collections.Counter(), []

    def jobs():
        for seed in itertools.count(a.seed):
            if time.time() > end:
                return
            yield a.mode, seed, os.path.abspath(a.dir)

    # `fork` keeps TROTH. The jobs are cut into groups, so that the time is looked at now and then.
    with multiprocessing.get_context("fork").Pool(a.jobs) as pool:
        source = jobs()
        while group := list(itertools.islice(source, 8 * a.jobs)):
            for c, n in pool.imap_unordered(evaluator if a.mode == "evaluator" else one, group):
                count += c
                notes += n
            last = group[-1][1]
    print(f"{a.mode}: seeds {a.seed} to {last}")
    for kind, n in sorted(count.items(), key=lambda x: (-x[1], x[0])):
        print(f"{n:7} {kind}")
    loud = [n for n in notes if any(k in n for k in ("WRONG", "EXIT", "lang.py"))]
    quiet = [n for n in notes if n not in loud]
    print("\n".join(loud[:50] + quiet[: a.show]))
    return bool(loud)


if __name__ == "__main__":
    sys.exit(main())
