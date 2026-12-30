"""All trees that the `is_..` rules of frontend/parser.troth allow for a text, without unused fields and nodes that belong to nothing.
    python3 out/trees.py NATIVE FITS SEED COUNT
The rules below are my transcription. Every tree that it finds is put to `all_fit`, so what it finds is real; that it finds all is only as good as this file."""
import random, subprocess, sys
from collections import Counter
from functools import lru_cache
sys.path.insert(0, __file__.rsplit("/", 1)[0]); sys.setrecursionlimit(10**6)
from front import OPS, CONST, Tree, ERR
import cases, grammar
O = {n: k for k, n in OPS.items()}; K = {n: int(v) for n, v in CONST.items() if n not in O}
s = lambda *cs: frozenset(ord(c) if len(c) == 1 else K[c] for c in cs)
NAME, NUM = s("NAME", "LEN"), s("PLAIN", "NUMBER", "BYTE")
def c(label, lo, hi, no=()): return ("child", label, tuple(o for o in range(O[lo], O[hi] + 1) if o in OPS and OPS[o] not in no))
X = lambda label: c(label, "AN_INT", "A_QUANTIFIER")
TY = lambda label: c(label, "A_TYPE", "A_TUPLE_TYPE")
def L(label, what, least=0, most=99): return ("list", label, O[what], least, most)
def one(label, *ops): return ("child", label, tuple(O[o] for o in ops))
BIN = {"A_PRODUCT": "*/%", "A_SUM": "+-", "AN_AND": ["BOTH"], "AN_OR": ["EITHER"], "A_COMPARISON": ["EQUALS", "DIFFERS", "<", "ATMOST", ">", "ATLEAST"]}
R = {
    "AN_INT": [[NUM]], "A_BOOL": [[s("TRUE", "FALSE")]], "A_NAME": [[NAME]], "A_RESULT": [[s("RESULT")]],
    "AN_OLD": [[s("OLD"), s("("), NAME, s(")")]], "A_FINAL": [[s("FINAL"), s("("), NAME, s(")")]],
    "A_GROUP": [[s("("), c("a", "AN_INT", "A_QUANTIFIER", ["A_BORROW"]), s(")")]],
    "A_CALL": [[NAME, s("("), L("a", "EXPRS"), s(")")]], "A_STRUCT": [[NAME, s("{"), L("a", "INITS"), s("}")]],
    "A_VARIANT": [[NAME, s("PATH"), NAME], [NAME, s("PATH"), NAME, s("("), L("a", "EXPRS", 1), s(")")]],
    "A_PATTERN": [[NAME, s("PATH"), NAME], [NAME, s("PATH"), NAME, s("("), L("a", "BINDINGS", 1), s(")")]],
    "A_TUPLE": [[s("("), L("a", "EXPRS", 2), s(")")]], "AN_ARRAY": [[s("["), L("a", "EXPRS", 1), s("]")]],
    "A_FILL": [[s("["), X("a"), s(";"), X("b"), s("]")]], "A_PERMUTATION": [[s("PERMUTATION"), s("("), L("a", "EXPRS", 2, 2), s(")")]],
    "AN_IF": [[s("IF"), X("a"), one("b", "A_BLOCK")], [s("IF"), X("a"), one("b", "A_BLOCK"), s("ELSE"), one("c", "AN_IF", "A_BLOCK")]],
    "A_MATCH": [[s("MATCH"), X("a"), s("{"), L("b", "ARMS"), s("}")]],
    "A_FIELD": [[c("a", "AN_INT", "A_LENGTH"), s("."), NAME]], "A_COMPONENT": [[c("a", "AN_INT", "A_LENGTH"), s("."), s("PLAIN")]],
    "A_LENGTH": [[c("a", "AN_INT", "A_LENGTH"), s("."), s("LEN"), s("("), s(")")]], "AN_INDEX": [[c("a", "AN_INT", "A_LENGTH"), s("["), X("b"), s("]")]],
    "A_MINUS": [[s("-"), c("a", "AN_INT", "A_BORROW")]], "A_NOT": [[s("!"), c("a", "AN_INT", "A_BORROW")]], "A_BORROW": [[s("&"), s("MUT"), c("a", "AN_INT", "A_LENGTH")]],
    "AN_AS": [[c("a", "AN_INT", "AN_AS"), s("AS"), TY("b")]],
    "AN_IMPLICATION": [[c("a", "AN_INT", "AN_OR"), s("IMPLIES"), X("b")]],
    "A_QUANTIFIER": [[s("FORALL", "EXISTS"), NAME, s("IN"), c("a", "AN_INT", "AN_OR"), s("UPTO"), c("b", "AN_INT", "AN_OR"), s(":"), X("c")]],
    "A_TYPE": [[NAME]], "AN_ARRAY_TYPE": [[s("["), TY("a"), s("]")]], "A_TUPLE_TYPE": [[s("("), s(")")], [s("("), L("a", "TYPES", 2), s(")")], [s("("), one("a", "TYPES"), s(")")]],
    "A_BLOCK": [[s("{"), s("}")], [s("{"), one("a", "STATEMENTS"), s("}")], [s("{"), X("b"), s("}")], [s("{"), one("a", "STATEMENTS"), X("b"), s("}")]],
    "A_LET": [[s("LET"), s("("), L("a", "NAMES", 2), s(")"), s("="), X("c"), s(";")], [s("LET"), one("a", "NAMES"), s("="), X("c"), s(";")], [s("LET"), one("a", "NAMES"), s(":"), TY("b"), s("="), X("c"), s(";")]],
    "AN_ASSIGNMENT": [[X("a"), s("="), X("b"), s(";")]], "A_VALUE": [[X("a"), s(";")]], "A_BRANCH": [[one("a", "AN_IF", "A_MATCH")]],
    "A_WHILE": [[s("WHILE"), X("a"), one("b", "CLAUSES"), one("c", "A_BLOCK")]],
    "A_RETURN": [[s("RETURN"), s(";")], [s("RETURN"), X("a"), s(";")]], "AN_ASSERT": [[s("ASSERT"), X("a"), s(";")]], "A_PROVE": [[s("PROVE"), X("a"), s(";")]],
    "AN_ARM": [[s("_"), s("ARROW"), ("child", "b", X("b")[2] + (O["A_BLOCK"],))], [one("a", "A_PATTERN"), s("ARROW"), ("child", "b", X("b")[2] + (O["A_BLOCK"],))]],
    "A_BINDING": [[s("MUT"), NAME], [NAME | s("_")]], "A_PARAMETER": [[s("MUT"), NAME, s(":"), TY("a")], [NAME, s(":"), TY("a")], [NAME, s(":"), s("&"), s("MUT"), TY("a")]],
    "AN_INIT": [[NAME, s(":"), X("a")]], "A_CASE": [[NAME], [NAME, s("("), L("a", "TYPES", 1), s(")")]],
    "A_SIGNATURE": [[s("("), L("a", w), s(")")] + r for w in ("PARAMETERS", "FIELDS") for r in ([], [s("GIVES"), TY("b")])],
    "CLAUSES": [a + b + e for a in ([], [one("a", "A_CLAUSE")]) for b in ([], [one("b", "A_CLAUSE")]) for e in ([], [one("c", "A_MEASURE")])],
    "A_CLAUSE": [[s("REQUIRES", "ENSURES", "INVARIANT"), s("{"), L("a", "EXPRS"), s("}")]], "A_MEASURE": [[s("DECREASES"), X("a")]],
    "A_FUNCTION": [[s("FN"), NAME, one("a", "A_SIGNATURE"), one("b", "CLAUSES"), one("c", "A_BLOCK")]], "A_SPEC": [[s("SPEC"), s("FN"), NAME, one("a", "A_SIGNATURE"), s("{"), X("b"), s("}")]],
    "A_STRUCTURE": [[s("STRUCT"), NAME, s("{"), L("a", "FIELDS"), s("}")]], "AN_ENUM": [[s("ENUM"), NAME, s("{"), L("a", "CASES"), s("}")]],
    "A_CONSTANT": [[s("CONST"), NAME, s(":"), TY("a"), s("="), one("b", "AN_INT", "A_BOOL", "A_MINUS"), s(";")]],
}
for n, syms in BIN.items(): R[n] = [[("child", "a", tuple(range(1, O[n] + (n != "A_COMPARISON")))), s(*syms), ("child", "b", tuple(range(1, O[n])))]]
E = tuple(o for o in range(1, O["A_QUANTIFIER"] + 1))
ITEM = {"EXPRS": E, "TYPES": TY("a")[2], "STATEMENTS": tuple(range(O["A_LET"], O["A_PROVE"] + 1)), "ITEMS": tuple(range(O["A_FUNCTION"], O["A_CONSTANT"] + 1)), "ARMS": (O["AN_ARM"],), "INITS": (O["AN_INIT"],), "CASES": (O["A_CASE"],), "NAMES": (O["A_BINDING"],), "BINDINGS": (O["A_BINDING"],), "PARAMETERS": (O["A_PARAMETER"],), "FIELDS": (O["A_PARAMETER"],)}
TOO_MANY = 40

class All:
    """A tree is `(op, from, to, a, b, c)`, with trees or None as children."""
    def __init__(self, kind):
        self.k = kind; self.node = lru_cache(None)(self.node_); self.parts = lru_cache(None)(self.parts_); self.rules = {}
        # Which tokens a node can start with, to be quick.
    def node_(self, op, i, j):
        name, out = OPS[op], []
        if name in ITEM:
            for m in range(i, j):
                items = [x for o in ITEM[name] for x in self.node(o, m, j)] if m > i or True else []
                if not items: continue
                if name == "NAMES" and self.k[m] == ord("_"): continue
                if name == "FIELDS" and (self.k[m] == K["MUT"] or self.k[m + 2] == ord("&")): continue
                if m == i: before = [None]
                else:
                    before = []
                    if name in ("STATEMENTS", "ITEMS", "ARMS"): before += self.node(op, i, m)
                    if O[name] <= O["NAMES"] and self.k[m - 1] == ord(",") and m - 1 > i: before += self.node(op, i, m - 1)
                out += [(op, i, j, x, b, None) for x in items for b in before]
        else:
            for r in range(len(R[name])):
                for ch in self.parts(name, r, 0, i, j):
                    d = dict(ch); out.append((op, i, j, d.get("a"), d.get("b"), d.get("c")))
            if name in ("CLAUSES",): out = [t for t in out if not (t[3] and self.k[t[3][1]] == K["ENSURES"]) and not (t[4] and self.k[t[4][1]] != K["ENSURES"])]
            if name == "A_WHILE": out = [t for t in out if self.k[t[3][2]] not in (K["REQUIRES"], K["ENSURES"]) and not t[4][4]]
            if name == "A_FUNCTION": out = [t for t in out if self.k[t[3][2]] != K["INVARIANT"] and not (t[3][3] and t[3][3][0] == O["FIELDS"])]
            if name == "A_SPEC": out = [t for t in out if t[3][4] and not (t[3][3] and t[3][3][0] == O["PARAMETERS"])]
            if name == "A_CONSTANT": out = [t for t in out if t[4][0] != O["A_MINUS"] or t[4][3][0] == O["AN_INT"]]
            if name in ("A_SIGNATURE", "A_TUPLE_TYPE"): out = list(dict.fromkeys(out))
        if len(out) > TOO_MANY: raise OverflowError
        return out
    def parts_(self, name, r, n, i, j):
        rule = R[name][r]
        if n == len(rule): return [()] if i == j else []
        p = rule[n]
        # The last part and terminals at the end.
        if isinstance(p, frozenset): return self.parts(name, r, n + 1, i + 1, j) if i < j and self.k[i] in p else []
        rest = len(rule) - n - 1; out = []
        ends = range(i, j + 1) if rest else [j]
        for m in ends:
            if rest and isinstance(rule[n + 1], frozenset) and (m >= j or self.k[m] not in rule[n + 1]): continue
            if m == i and not (p[0] == "list" and p[3] == 0 or p[0] == "child" and p[2] == (O["CLAUSES"],)): continue
            tails = self.parts(name, r, n + 1, m, j)
            if not tails: continue
            if p[0] == "child": here = [x for o in p[2] if o in OPS for x in self.node(o, i, m)]
            else:
                _, label, what, least, most = p
                here = [None] if m == i else self.node(what, i, m) + (self.node(what, i, m - 1) if m - 1 > i and self.k[m - 1] == ord(",") else [])
                def size(x):
                    n = 0
                    while x: n, x = n + 1, x[4]
                    return n
                here = [x for x in here if least <= size(x) <= most]
            out += [((p[1], x),) + t if x else t for x in here for t in tails]
        return out
    def files(self):
        n = len(self.k) - 1
        return [(O["A_FILE"], 0, n, x, None, None) for x in (self.node(O["ITEMS"], 0, n) if n else [None])]

def arrays(tree):
    parts = [[0], [0], [0], [0], [0], [0]]
    def put(t):
        if t is None: return 0
        ch = [put(x) for x in t[3:]]
        for p, v in zip(parts, (t[0], *ch, t[1], t[2])): p.append(v)
        return len(parts[0]) - 1
    put(tree); return parts

BARE = {O[n] for n in ("AN_IF", "A_WHILE", "A_MATCH", "A_MEASURE")}
PASS = {O[n] for n in ("A_FIELD", "A_COMPONENT", "A_LENGTH", "A_MINUS", "A_NOT", "A_BORROW", "AN_AS", "A_PRODUCT", "A_SUM", "A_COMPARISON", "AN_AND", "AN_OR", "AN_IMPLICATION", "A_QUANTIFIER")}
BRANCHES = (O["AN_IF"], O["A_MATCH"])
def broken(t, kind, bare=False):
    """Which of the three rules that no clause states this tree breaks: a set of 'struct', 'arm' and 'branch'."""
    if t is None: return set()
    op, i, j, a, b, c = t; out = set(); starts = kind[i] in (K["IF"], K["MATCH"])
    if op == O["A_STRUCT"] and bare: out.add("struct")
    if op == O["ARMS"] and b and b[2] == i_(a) and b[3][4][0] != O["A_BLOCK"]: out.add("arm")
    if op == O["STATEMENTS"] and i_(a) is not None and kind[a[1]] in (K["IF"], K["MATCH"]):
        if not (a[0] == O["A_BRANCH"] and kind[a[2]] != ord("}") or a[0] == O["A_VALUE"] and a[3][0] in BRANCHES): out.add("branch")
    if op == O["A_BLOCK"] and b and kind[b[1]] in (K["IF"], K["MATCH"]) and b[0] not in BRANCHES: out.add("branch")
    down = [bare if op in PASS else False] * 3
    if op in BARE: down[0] = True
    if op == O["AN_INDEX"]: down[0] = bare
    # `else if` has a condition of its own, and blocks start anew.
    for x, d in zip((a, b, c), down): out |= broken(x, kind, d)
    return out
def i_(t): return t[1] if t else None

def main():
    native, fits, seed, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    r = random.Random(seed)
    texts = [cases.whole(x) for x in cases.CASES if len(x["text"]) < 250]
    for loose, whole in ((False, True), (True, False), (False, False)):
        G = grammar.grammar(loose, whole)
        for _ in range(count): texts.append(" ".join(grammar.make(G, r, grammar.N("item"), r.randint(1, 4))))
    out = subprocess.run([native], input="".join(t.encode().hex() + "\n" for t in texts), capture_output=True, text=True, check=True).stdout.splitlines()
    kinds_ = []; rows, what, skipped = [], [], 0; broke = Counter()
    nums = lambda q: [[int(n) for n in q.split(",") if n] for q in q.split(";")]
    for t, l, p in zip(texts, out[::2], out[1::2]):
        k, a, b, _, _, err, _ = nums(l)
        if err[0]: continue
        toks = [(kind, t.encode()[x:y].decode()) for kind, x, y in zip(k, a, b) if kind > 2]
        if len(toks) > 60: skipped += 1; continue
        q = nums(p); kind = [k for k, _ in toks] + [0]
        try: all_ = All(kind).files()
        except OverflowError: skipped += 1; continue
        found = [arrays(x) for x in all_]
        kinds_.append((kind, all_))
        rows += [(kind, f) for f in found]
        T = [x for _, x in toks]
        def order(parts):  # the numbers of nodes depend on when they were made
            return Tree(T, parts).file() if OPS[parts[0][-1]] == "A_FILE" else None
        good = sum(not broken(x, kind) for x in all_); expected = 0 if q[9][0] else 1
        if good != expected and ERR.get(str(q[9][0])) != "nesting-too-deep": print("NOT EXPLAINED", good, "trees that keep the three rules:", t)
        for x in all_: broke.update([" and ".join(sorted(broken(x, kind))) or "none"])
        what.append((t, ERR[str(q[9][0])] if q[9][0] else None, None if q[9][0] else order(q[:6]), [order(f) for f in found]))
    line = lambda kind, parts: ";".join(",".join(map(str, p)) for p in [kind] + parts) + "\n"
    ok = subprocess.run([fits], input="".join(line(k, p) for k, p in rows), capture_output=True, text=True, check=True).stdout.split()
    trees_ = [x for _, xs in kinds_ for x in xs]; ks = [k for k, xs in kinds_ for _ in xs]; assert len(trees_) == len(ok)
    differ = [(k, x) for k, x, o in zip(ks, trees_, ok) if (o == "1") != (broken(x, k) <= {"struct"})]
    print("all_fit accepts exactly the trees that break none of the rules except 'struct':", not differ, len(differ), differ[:2])
    print(len(what), "texts,", skipped, "left out;", len(rows), "trees,", ok.count("1"), "accepted by all_fit")
    print("which of the three rules the trees break:", dict(broke))
    missing = [w for w in what if w[1] is None and w[2] not in w[3]]
    print("the tree of the parser isn't among those found:", len(missing), missing[:2])
    two = [w for w in what if w[1] is None and len(w[3]) > 1]; wrong = [w for w in what if w[1] and w[3]]
    print(len(two), "texts with several trees;", len(wrong), "texts with an error and a tree, by error:", {e: sum(w[1] == e for w in wrong) for e in {w[1] for w in wrong}})
    for w in sorted(two, key=lambda w: len(w[0]))[:int(sys.argv[5]) if len(sys.argv) > 5 else 25]:
        print("SEVERAL", w[0]); print("    parser", w[2]); [print("    also  ", x) for x in w[3] if x != w[2]][:3]
        if len(set(w[3])) < len(w[3]): print("    (and", len(w[3]) - len(set(w[3])), "that look the same)")
    for e in {w[1] for w in wrong}:
        for w in sorted((w for w in wrong if w[1] == e), key=lambda w: len(w[0]))[:14]: print("ERROR", e, w[0], "\n    tree", w[3][0])
if __name__ == "__main__": main()
