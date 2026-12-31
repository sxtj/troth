#!/usr/bin/env python3
"""claims.py FROM TO: `troth prove` on random functions whose `requires` allows exactly one input, with random claims in `ensures`, `prove` and
invariants. My evaluator says whether the one run faults or meets a claim that is false. If it does and `troth prove` accepts, a false contract verified."""
import collections, json, os, random, re, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
import oracle
from compare import TROTH, TROTHCK, WORK, sh
from oracle import MATH, BOOL, Outside, isint, scalar

count = collections.Counter()


class World(oracle.World):
    """Also evaluates claims inside of functions."""
    broken, olds = None, {}

    def exec(self, s, env):
        if s[0] == "prove": self.claim_("prove", s[1], env)
        if s[0] == "while":
            while True:
                for c in s[2]: self.claim_("invariant", c, env)
                if not self.ev(s[1], env): return
                self.run(s[4], env)
        return super().exec(s, env)

    def call(self, f, args):
        """Every contract on the way counts, also those of the functions that are called."""
        keep, self.olds = self.olds, {("old", id(v)): a for v, a in zip(f.params, args)}
        entry = {id(v): a for v, a in zip(f.params, args)}
        for c in f.req: self.claim_("requires", c, entry)
        res, finals = super().call(f, args)
        env = {**entry, "result": res, **{("final", id(v)): a for v, a in zip([v for v in f.params if v.kind == "ref"], finals)}}
        for c in f.ens: self.claim_("ensures", c, env)
        self.olds = keep
        return res, finals

    def claim_(self, kind, c, env):
        try: ok = self.sp(c, {**env, **self.olds}, True)
        except Outside: ok = False
        if not ok and not self.broken: self.broken = kind

    def audit(self, f, args):
        """None if everything is true, or what isn't."""
        self.broken = None
        # `requires` with an index out of bounds
        try:
            self.steps = 0
            if not all(self.sp(c, {id(v): a for v, a in zip(f.params, args)}, True) for c in f.req): return "requires"
        except Outside: return "requires"
        o = self.outcome(f, args)
        if o[0] == "fault": return "fault " + o[1]
        return self.broken or (None if o[4] else "ensures")


def pin(w, e, v, out):
    """Claims that say that `e` has this value."""
    t = e[1]
    if isint(t): out.append(("cmp", BOOL, "==", e, ("int", MATH, v)))
    elif t == BOOL: out.append(e if v else ("not", BOOL, e))
    elif t[0] == "arr":
        out.append(("cmp", BOOL, "==", ("len", MATH, e), ("int", MATH, len(v))))
        for i, x in enumerate(v): pin(w, ("index", t[1], e, ("int", MATH, i)), x, out)
    elif t[0] == "enum":
        def arm(i, ts):
            if i != v.i: return (i, [None] * len(ts), ([], ("bool", BOOL, False)))
            xs = [oracle.Var(f"w{id(v) % 9999}_{len(out)}_{j}", c, False) for j, c in enumerate(ts)]
            inner = []
            for x, c in zip(xs, v.fs): pin(w, ("var", x.ty, x), c, inner)
            return (i, xs, ([], conj(inner)))
        out.append(("match", BOOL, e, [arm(i, ts) for i, (_, ts) in enumerate(w.enums[t[1]][1])]))
    else:
        # A whole struct, if a literal can say it.
        if w.scalars(t) is not None and hash((str(v), len(out))) % 2: out.append(("cmp", BOOL, "==", e, slit(w, v, t)))
        else:
            for i, (x, c) in enumerate(zip(v, w.comps(t))): pin(w, ("field", c, e, i), x, out)


def slit(w, v, t):
    if isint(t): return ("int", MATH, v)
    if t == BOOL: return ("bool", BOOL, v)
    if t[0] == "enum": return ("variant", t, v.i, [slit(w, x, c) for x, c in zip(v.fs, w.enums[t[1]][1][v.i][1])])
    es = [slit(w, x, c) for x, c in zip(v, w.comps(t))]
    return ("struct", t, list(enumerate(es))) if t[0] == "struct" else ("tuple", t, es)


def conj(cs):
    out = ("bool", BOOL, True)
    for c in cs: out = c if out[0] == "bool" and out[2] else ("logic", BOOL, "&&", out, c)
    return out


def tweak(g, w, v, t):
    """Another value that differs in one place."""
    if isint(t): return v + 1 if v < oracle.INTS[t[1]][1] else v - 1
    if t == BOOL: return not v
    if t[0] == "arr":
        if not v or g.chance(5): return v + [w.zero(t[1])] if scalar(t[1]) or w.scalars(t[1]) is not None else v
        i = g.g.randrange(len(v))
        return v[:i] + [tweak(g, w, v[i], t[1])] + v[i + 1:]
    if t[0] == "enum":
        vs = w.enums[t[1]][1]
        if len(vs) > 1 and (not v.fs or g.chance(40)):
            i = g.g.choice([i for i in range(len(vs)) if i != v.i])
            return oracle.V(i, tuple(g.value(c) for c in vs[i][1]))
        if not v.fs: return v
        i = g.g.randrange(len(v.fs))
        return oracle.V(v.i, v.fs[:i] + (tweak(g, w, v.fs[i], w.enums[t[1]][1][v.i][1][i]),) + v.fs[i + 1:])
    if not v: return v
    i = g.g.randrange(len(v))
    return v[:i] + (tweak(g, w, v[i], w.comps(t)[i]),) + v[i + 1:]


def make(seed):
    k = 0
    while True:
        k += 1
        try:
            g = oracle.Gen(f"c{seed}/{k}", provable=True)
            g.w.__class__ = World
            w = g.w
            for _ in range(g.g.randint(0, 2)): w.fns.append(g.function())
            f = g.function(g.chance(80))
            args = g.args(f)
            o = w.outcome(f, args)
            if o[0] == "fault" and g.chance(85): continue
            f.req = []
            for v, a in zip(f.params, args): pin(w, ("var", v.ty, v), a, f.req)
            r = g.g.random()
            if o[0] == "done" and r < .75:  # what comes out, or something else in one place
                outs = [(("result", f.ret), o[1])] + [(("final", v.ty, v), a) for v, a in zip([v for v in f.params if v.kind == "ref"], o[2])]
                f.ens = [] if r < .5 else [f.ens[0]]
                for e, a in outs: pin(w, e, tweak(g, w, a, e[1]) if g.chance(45) else a, f.ens)
            if g.chance(35):
                g.want_perm = True
                f.ens.append(g.claim(g.after(f), 1))
                g.want_perm = False
            w.fns.append(f)
            w.olds = {}
            return g, f, args
        except (oracle.Retry, oracle.TooLong): pass


def one(seed, dir):
    g, f, args = make(seed)
    w = g.w
    path = f"{dir}/{seed}.troth"
    open(path, "w").write(w.text(random.Random(seed)))
    try: wrong = w.audit(f, args)
    except oracle.TooLong: return []
    p = sh(TROTH, "prove", path, "--json")
    try: j = json.loads(p.stdout)
    except ValueError: return [f"seed {seed}: no JSON: {p.returncode} {p.stdout[:200]} {p.stderr[:400]}"]
    if "functions" not in j:
        codes = {d["code"] for d in j.get("diagnostics", j.get("errors", []))}
        count["refused " + ",".join(sorted(codes))] += 1
        return [] if codes & {"spec-too-large", "program-too-large", "type-too-large", "list-too-long"} else [f"seed {seed}: refused {p.stdout[:500]}"]
    me = next(x for x in j["functions"] if x["name"] == f.name)
    proved = me["status"] == "proved"
    count[("proved" if proved else "not proved") + (" and true" if wrong is None else " but false: " + wrong if proved else " and false: " + wrong)] += 1
    for u in w.used: count[("false" if wrong else "true and proved" if proved else "true, not proved") + " with " + u] += 1
    out = []
    if proved and wrong: out.append(f"seed {seed}: FALSE CONTRACT VERIFIED ({wrong}) {path}")
    kinds = collections.Counter(o["kind"] for o in me["obligations"] if not o["proved"])
    text = w.fn(f)
    # Without a kind, it is a function that this one calls.
    if not proved and wrong is None and kinds and os.environ.get("INCOMPLETE"): out.append(f"seed {seed}: true but not proved: {dict(kinds)} {path}")
    if (p.returncode == 0) != (j["status"] == "verified"): out.append(f"seed {seed}: exit code {p.returncode} {j['status']}")
    if any("lengths" in str(o) and not o["proved"] for o in me["obligations"]): out.append(f"seed {seed}: array-lengths")
    if not out: os.remove(path)
    return out


if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    dir = tempfile.mkdtemp(prefix="cla", dir=WORK)

    def safe(s):
        try: return one(s, dir)
        except Exception as e: return [f"seed {s}: {type(e).__name__} {e}"]
    with ThreadPoolExecutor(5) as pool:
        for r in pool.map(safe, range(a, b)):
            for l in r: print(l[:700], flush=True)
    print(dict(count), dir)
