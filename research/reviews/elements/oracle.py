#!/usr/bin/env python3
"""The oracle of the review of `&mut` (../mut/oracle.py), with elements of arrays as `&mut` arguments.

    python3 tools/limit.py --seconds 170 4 python3 research/reviews/elements/oracle.py run FIRST LAST
    python3 tools/limit.py --seconds 170 4 python3 research/reviews/elements/oracle.py prove FIRST LAST
    python3 research/reviews/elements/oracle.py show SEED | show-proof SEED

The meaning of such a call is `Gen.eval` here, and was written from LANGUAGE_SPEC.md: values and indices from left to right,
then every element has to exist, then those of one array have to be different, then the places are read. The final
values go to the elements that were found before the call. An index is any expression, often a call that changes the
array or another index. `WRONG=order|priority|again|same` gives the oracle another meaning, to see that it would notice.
"""
import collections, importlib.util, os, sys, threading

HERE = os.path.dirname(os.path.abspath(__file__))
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
HELPERS = [
    ([("i", I64, "ref")], block(("ifs", ("cmp", "<", name("i"), lit(2)), block(("assign", name("i"), ("bin", I64, "+", name("i"), lit(1)))),
                                 block(("assign", name("i"), lit(0)))), value=name("i"))),
    ([("a", ARR, "ref")], block(("ifs", ("cmp", ">", ("len", name("a")), ("lit", U64, 2)),
                                 block(("assign", name("a"), ("array", ARR, [("index", name("a"), lit(1)), ("index", name("a"), lit(0))]))),
                                 block(("assign", name("a"), ("array", ARR, [lit(5), lit(6), lit(7)])))), value=lit(1))),
    ([("x", I64, "ref"), ("y", I64, "ref")], block(("let", [(False, "t")], I64, name("x")), ("assign", name("x"), name("y")),
                                                   ("assign", name("y"), name("t")), value=lit(0))),
]


class Gen(old.Gen):
    entered = 0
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
        for j, (_, t, m) in enumerate(params):
            if m != "ref":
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
        return ("as", U8, x) if x[0] == "lit" and x in others and x[2] >= 0 else x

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

    def eval(self, e, env):
        if e[0] != "call" or not any(x[0] == "ref" and x[1][0] == "elem" for x in e[2]):
            return super().eval(e, env)
        before = [self.eval(x[1][1], env) if x[0] == "ref" and x[1][0] == "elem" else None for x in e[2]]
        args, at = [None] * len(e[2]), [None] * len(e[2])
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


def proof(seed):
    g, texts = plain_proof(seed)
    if g.place_fault and texts and texts[0][1] == "faults":
        texts = [(truth, f"faults at an element, {g.place_fault}", text) for truth, _, text in texts]
    elif g.entered:
        texts = [(truth, what + ", elements", text) for truth, what, text in texts]
    return g, texts


plain_proof, old.proof, old.Gen = old.proof, proof, Gen

if __name__ == "__main__":
    code = old.main(*sys.argv[1:])
    for k in sorted(seen) if sys.argv[1] in ("run", "prove") else []:
        print(f"{seen[k]:7} {k}")
    sys.exit(code)
