#!/usr/bin/env python3
"""The oracle of the review of `&mut` (../mut/oracle.py), with elements of arrays as `&mut` arguments.

    python3 tools/limit.py --seconds 170 4 python3 research/reviews/elements/oracle.py run FIRST LAST
    python3 tools/limit.py --seconds 170 4 python3 research/reviews/elements/oracle.py prove FIRST LAST
    python3 research/reviews/elements/oracle.py show SEED | show-proof SEED

The meaning of such a call is `Gen.eval` here, and was written from LANGUAGE_SPEC.md: values and indices from left to right,
then every element has to exist, then those of one array have to be different, then the places are read. The final
values go to the elements that were found before the call. An index is any expression, often a call that changes the
array or another index. With `SMALL=1`, a program is one call in which everything that happens can be seen.
`WRONG=order|priority|again|same` gives the oracle another meaning, to see that it would notice.
"""
import collections, importlib.util, os, sys, threading

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # Such files have local paths in them.
spec = importlib.util.spec_from_file_location("mut_oracle", os.path.join(HERE, "../mut/oracle.py"))
old = importlib.util.module_from_spec(spec)
spec.loader.exec_module(old)
from_old = ("BOOL", "I64", "U8", "U64", "INTS", "Fault", "Return", "TooLong", "apart")
BOOL, I64, U8, U64, INTS, Fault, Return, TooLong, apart = (getattr(old, n) for n in from_old)
WRONG = os.environ.get("WRONG")

seen, lock = collections.Counter(), threading.Lock()


def note(what):
    with lock:
        seen[what] += 1


name, lit = (lambda n: ("name", n)), (lambda n: ("lit", I64, n))
block = lambda *stmts, value=None: ("block", list(stmts), value)
ARR = ("arr", I64)
# Functions that every program has, for indices that change something: the next one of 0, 1 and 2, another array, a swap.
# The last one has values around its place.
HELPERS = [
    ([("i", I64, "ref")], block(("ifs", ("cmp", "<", name("i"), lit(2)), block(("assign", name("i"), ("bin", I64, "+", name("i"), lit(1)))),
                                 block(("assign", name("i"), lit(0)))), value=name("i"))),
    ([("a", ARR, "ref")], block(("ifs", ("cmp", ">", ("len", name("a")), ("lit", U64, 2)),
                                 block(("assign", name("a"), ("array", ARR, [("index", name("a"), lit(1)), ("index", name("a"), lit(0))]))),
                                 block(("assign", name("a"), ("array", ARR, [lit(5), lit(6), lit(7)])))), value=lit(1))),
    ([("x", I64, "ref"), ("y", I64, "ref")], block(("let", [(False, "t")], I64, name("x")), ("assign", name("x"), name("y")),
                                                   ("assign", name("y"), name("t")), value=lit(0))),
    ([("n", I64, False), ("x", I64, "ref"), ("m", I64, False)], block(("assign", name("x"), name("m")), value=name("n"))),
]


def pure(e):
    """Has no effects, so that evaluating it once more, only to count something, changes nothing."""
    return not isinstance(e, (tuple, list)) or not (e and e[0] in ("call", "block")) and all(map(pure, e))


def changed(e):
    """The places that the calls in an index change."""
    if isinstance(e, tuple) and e and e[0] == "call":
        return [x[1][1] if x[1][0] == "elem" else x[1] for x in e[2] if x[0] == "ref"]
    return []


class Gen(old.Gen):
    claim, entered = None, 0
    place_fault = None

    def __init__(self, seed, proof=False):
        super().__init__(seed, proof)
        for params, body in HELPERS:
            self.fns.append({"params": params, "ret": I64, "req": None, "ens": None, "body": body})

    def call_to(self, i, params, env, d, calls):
        r, args, taken = self.r, [None] * len(params), []
        free = lambda p: p[2] and all(apart(p[0], q) for q, _ in taken)
        for j, (_, t, m) in enumerate(params):
            if m != "ref":
                continue
            also = lambda p: p[2] and p[1] == ("arr", t) and any(q == p[0] and x for q, x in taken)
            p = r.random() < 0.6 and self.path(env, also)
            p = p or r.random() < 0.6 and self.path(env, lambda p: p[1] == ("arr", t) and (free(p) or also(p)))
            if p:
                x = self.index(p[0], env, d, calls, [x for q, x in taken if q == p[0]])
                taken.append((p[0], x))
                args[j] = ("ref", ("elem", p[0], x))
                continue
            p = self.path(env, lambda p: p[1] == t and free(p))
            if not p:
                return None
            taken.append((p[0], None))
            args[j] = ("ref", p[0])
        moved = [q for _, x in taken for q in changed(x)]
        for j, (_, t, m) in enumerate(params):
            if m != "ref" and moved and r.random() < 0.6:
                # What an index changes, before or after that.
                near = [p for p in self.paths(env) if not all(apart(p[0], q) for q in moved)]
                values = [p[0] for p in near if p[1] == t] + [("index", p[0], lit(0)) for p in near if p[1] == ("arr", t)]
                args[j] = r.choice(values) if values else None
            if m != "ref" and not args[j]:
                same = [p for p in self.paths(env) if p[1] == t and not all(apart(p[0], q) for q, _ in taken)]
                args[j] = r.choice(same)[0] if same and r.random() < 0.4 else self.expr(t, env, d - 1, calls)
        return ("call", i, args)

    def index(self, array, env, d, calls, others):
        r, k = self.r, self.r.random()
        x = None
        if k < 0.35 or d < -1:
            x = ("lit", I64, r.choice([0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 3, -1]))
        elif k < 0.45 and others:
            x = r.choice(others)
        elif k < 0.7 and calls:
            i = r.choice([0, 0, 1, 2])
            # Often this array, or a variable that is another index.
            ps = [q for q in others if q[0] == "name" and any(p == (q, I64, True) for p in self.paths(env))] if i == 0 else []
            if i == 1 and (array, ARR, True) in self.paths(env):
                ps = [array]
            x = ("call", i, [("ref", r.choice(ps))]) if ps else self.call_to(i, self.fns[i]["params"], env, d - 1, calls)
        elif k < 0.8:
            p = self.path(env, lambda p: p[1][0] == "int")
            x = p and p[0]
        elif k < 0.85:
            x = ("bin", U64, "-", ("len", array), ("lit", I64, 1))
        elif k < 0.95 and calls:
            t = r.choice([f["ret"] for f in self.fns] or [BOOL])
            x = t[0] == "int" and self.call_like(t, env, d - 1, calls)
        x = x or self.expr(r.choice(INTS), env, d - 1, calls)
        # Equal literals are an error.
        return ("bin", I64, "+", x, lit(0)) if x[0] == "lit" and x in others else x

    def call_stmt(self, env, d, calls):
        out = []
        for _, t, m in self.r.choice(self.fns)["params"]:
            if m == "ref" and t[0] in ("int", "bool") and self.r.random() < 0.6:
                name = self.new_name(env)
                t = ("arr", t)
                items = [self.const(t[1], self.value(t[1])) for _ in range(self.r.randint(2, 5))]
                out.append(("let", [(True, name)], t, ("array", t, items)))
                env = env + [(name, t, True)]
        some, env = super().call_stmt(env, d, calls)
        return out + some, env

    def show(self, e, spec=False):
        return f"{self.show(e[1])}[{self.show(e[2])}]" if e[0] == "elem" else super().show(e, spec)

    def spec_value(self, e, env, before, result):
        """The old oracle is from before decision 13: a claim that needs an index outside of its array is false."""
        if e is self.claim:
            self.outside = False
            value = super().spec_value(e, env, before, result)
            return value and not self.outside
        v = lambda e, env=env: self.spec_value(e, env, before, result)
        if e[0] == "index" and not 0 <= v(e[2]) < len(v(e[1])[1]):
            self.outside = True
        if e[0] in ("forall", "exists"):  # Every value counts.
            values = [v(e[4], env + [[e[1], i]]) for i in range(v(e[2]), v(e[3]))]
            return all(values) if e[0] == "forall" else any(values)
        return super().spec_value(e, env, before, result)

    def again(self, e, env):
        try:
            return self.eval(e, env)
        except Fault:
            return None

    def eval(self, e, env):
        if e[0] != "call" or not any(x[0] == "ref" and x[1][0] == "elem" for x in e[2]):
            return super().eval(e, env)
        before = [self.eval(x[1][1], env) if x[0] == "ref" and x[1][0] == "elem" else None for x in e[2]]
        args, at = [None] * len(e[2]), [None] * len(e[2])
        plain = [(j, x) for j, x in enumerate(e[2]) if x[0] != "ref" and pure(x)]
        first = {j: self.again(x, env) for j, x in plain}
        todo = list(enumerate(e[2]))
        if WRONG == "order":
            todo.sort(key=lambda x: x[1][0] == "ref")
        for j, x in todo:
            if x[0] != "ref":
                args[j] = self.eval(x, env)
            elif x[1][0] == "elem":
                at[j] = self.eval(x[1][2], env)
        elements = [(x[1][1], at[j]) for j, x in enumerate(e[2]) if at[j] is not None]
        if any(b and b != self.eval(x[1][1], env) for b, x in zip(before, e[2])):
            note("an array changed while the arguments of its call were evaluated")
        for j, x in plain:
            if args[j] != self.again(x, env):
                note("values that a later argument changed")
            if args[j] != first[j]:
                note("values that an earlier argument changed")
        twice = any(p == q and i == j for k, (p, i) in enumerate(elements) for q, j in elements[:k])
        checks = [("bounds", any(not 0 <= i < len(self.eval(a, env)[1]) for a, i in elements)), ("assert", twice)]
        if WRONG == "priority":
            checks.reverse()
        for fault, happens in checks:
            if happens and not (WRONG == "same" and fault == "assert"):
                self.place_fault = fault
                note(f"calls with a fault at an element: {fault}")
                raise Fault(fault)
        for j, x in enumerate(e[2]):
            if x[0] == "ref":
                args[j] = self.eval(x[1], env) if at[j] is None else self.eval(x[1][1], env)[1][at[j]]
        if self.depth > 30:
            raise TooLong
        self.entered += 1
        note("calls entered with an element")
        if len({str(a) for a, _ in elements}) < len(elements):
            note("calls entered with two elements of one array")
        v, finals = self.run(e[1], args)
        for (j, x), final in zip([(j, x) for j, x in enumerate(e[2]) if x[0] == "ref"], finals):
            i = at[j]
            if i is not None and WRONG == "again":
                i = self.eval(x[1][2], env)
            self.put(x[1] if i is None else x[1][1], i, final, env)
            self.borrows += 1
        return v


class Small(Gen):
    """One call with random arguments, where everything shows in the result: what the function got, and all variables."""

    def value(self, t):
        if t == I64:
            return self.r.choice([-1, 0, 0, 1, 1, 2, 2, 3])
        return ("arr", tuple(self.r.sample(range(-1, 5), self.r.randint(1, 4)))) if t == ARR else super().value(t)

    def number(self, d):
        r, v = self.r, name(self.r.choice("ij"))
        array = name(r.choice("ab"))
        some = [lambda: v, lambda: v, lambda: ("index", array, lit(0)), lambda: ("index", array, v)]
        some += [lambda: ("as", I64, ("len", array)), lambda: lit(r.randint(0, 2))]
        if d > 0:
            some += [lambda: ("call", 0, [("ref", v)])] * 4 + [lambda: ("call", 1, [("ref", array)])] * 2
            some += [lambda: self.call_with(2, d - 1), lambda: self.call_with(3, d - 1)] * 2
            some += [lambda: ("bin", I64, r.choice("/%"), lit(10), self.number(d - 1)), lambda: ("as", old.INTS[0], self.number(d - 1))]
            some += [lambda: ("if", ("cmp", r.choice(["<", "=="]), self.number(0), self.number(0)),
                              ("block", [("return", self.const(self.ret, self.value(self.ret)))], None), ("value", self.number(d - 1)))]
        x = r.choice(some)()
        return ("as", I64, x) if x[0] == "as" and x[1] != I64 else x

    def call_with(self, i, d):
        """With places that are apart, as far as the compiler can see."""
        r, args, taken = self.r, [], []
        for _, t, m in self.fns[i]["params"]:
            if m != "ref":
                args.append(name(r.choice("ab")) if t == ARR else self.number(d))
                continue
            free = [n for n in ("ab" if t == ARR else "ij") if all(q != name(n) for q, _ in taken)]
            arrays = [n for n in "ab" if t == I64 and all(q != name(n) or x for q, x in taken)]
            if not free and not arrays:
                return lit(1)
            n = r.choice(arrays if arrays and r.random() < 0.8 else free or arrays)
            x = None
            if n in "ab" and t == I64:
                x = self.number(d)
                x = x if x[0] != "as" or x[1] != I64 else x[2]
                x = ("bin", I64, "+", x, lit(0)) if x[0] == "lit" and (name(n), x) in taken else x
            taken.append((name(n), x))
            args.append(("ref", ("elem", name(n), x) if x else name(n)))
        return ("call", i, args)

    def program(self):
        r = self.r
        self.enums, self.structs, self.specs, self.fixed = [], [], [], set("abij")
        params = [(f"p{k}", ARR if r.random() < 0.2 else I64, r.choice(["ref", False])) for k in range(r.randint(2, 5))]
        ret = ("tup", tuple(t for _, t, _ in params))
        stmts = [("let", [(False, "all")], None, ("tuple", [name(n) for n, _, _ in params]))]
        for k, (n, t, m) in enumerate(params):
            if m == "ref":
                stmts.append(("assign", name(n), lit(100 + k) if t == I64 else ("array", ARR, [lit(100 + k), lit(1)])))
        self.fns.append({"params": params, "ret": ret, "req": None, "ens": None, "body": ("block", stmts, name("all"))})
        self.params, self.ret = [("a", ARR, "ref"), ("i", I64, "ref"), ("b", ARR, "ref"), ("j", I64, "ref")], ret
        call = self.call_with(len(self.fns) - 1, 2)
        self.snap = ["snap", {n: (t, m) for n, t, m in self.params}, None]
        call = call if call[0] == "call" else self.const(ret, self.value(ret))
        body = ("block", [("let", [(False, "r")], None, call), self.snap], name("r"))
        self.fns.append({"params": self.params, "ret": ret, "req": None, "ens": None, "body": body})
        return self

    proof_program = program


def outcome(g, i, args):
    g.claim = g.fns[i]["ens"]
    return plain_outcome(g, i, args)


def proof(seed):
    g, texts = plain_proof(seed)
    if g.place_fault and texts and texts[0][1] == "faults":
        texts = [(truth, f"faults at an element, {g.place_fault}", text) for truth, _, text in texts]
    elif g.entered:
        texts = [(truth, what + ", elements", text) for truth, what, text in texts]
    return g, texts


plain_proof, plain_outcome = old.proof, old.outcome
old.proof, old.outcome, old.Gen = proof, outcome, Small if os.environ.get("SMALL") else Gen

if __name__ == "__main__":
    code = old.main(*sys.argv[1:])
    for k in sorted(seen) if sys.argv[1] in ("run", "prove") else []:
        print(f"{seen[k]:7} {k}")
    sys.exit(code)
