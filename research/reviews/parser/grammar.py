"""The grammar of LANGUAGE_SPEC.md as data, a recognizer that tries everything, and random texts.
    python3 out/grammar.py HARNESS NATIVE SEED COUNT
1. Random derivations of the grammar must be accepted by both parsers.
2. Texts with one to three tokens changed must be accepted exactly if the grammar derives them. For this, the grammar is made looser in the
   four places where the parsers leave the error to a later step (LOOSE), and an `if` or `match` that starts a statement is all of it (WHOLE)."""
import glob, random, re, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0]); sys.setrecursionlimit(10**6)

def seq(*xs): return ("seq",) + xs
def alt(*xs): return ("alt",) + xs
def opt(x): return ("opt", x)
def star(x): return ("star", x)
def some(x): return opt(seq(x, star(seq(",", x)), opt(",")))      # X,*
def two(x): return seq(x, ",", x, star(seq(",", x)), opt(","))     # at least two
N = lambda n: ("nt", n)
KEYWORDS = set("const fn spec struct enum let mut if else match while return assert prove true false as requires ensures invariant decreases forall exists in result old final permutation _".split())
TOKEN = re.compile(r"//[^\n]*|b'(?:\\.|[^\\])'|\w+|==>|\.\.|->|=>|::|==|!=|<=|>=|&&|\|\||\S")
NAMES, INTS = ["a", "b", "f", "S", "len", "x1"], ["0", "1", "0x1F", "1_0", "b'z'"]

def grammar(loose, whole):
    G = {"file": star(N("item")), "NAME": ("name",), "INT": ("int",)}
    G["item"] = alt(
        seq("fn", N("NAME"), "(", some(N("param")), ")", opt(seq("->", N("type"))), opt(seq("requires", N("clauses"))), opt(seq("ensures", N("clauses"))), opt(seq("decreases", N("spec1"))), N("block")),
        seq("spec", "fn", N("NAME"), "(", some(seq(N("NAME"), ":", N("type"))), ")", "->", N("type"), "{", N("spec0"), "}"),
        seq("struct", N("NAME"), "{", some(seq(N("NAME"), ":", N("type"))), "}"),
        seq("enum", N("NAME"), "{", some(seq(N("NAME"), opt(seq("(", N("type"), star(seq(",", N("type"))), opt(","), ")")))), "}"),
        seq("const", N("NAME"), ":", N("type"), "=", alt(seq(opt("-"), N("INT")), "true", "false"), ";"))
    G["param"] = alt(seq(opt("mut"), N("NAME"), ":", N("type")), seq(N("NAME"), ":", "&", "mut", N("type")))
    G["clauses"] = seq("{", some(N("spec0")), "}")
    G["type"] = alt(N("NAME"), seq("[", N("type"), "]"), seq("(", ")"), seq("(", N("type"), ")"), seq("(", two(N("type")), ")"))
    code = "spec" if loose else "expr"
    head = lambda x: ("not", ("if", "match"), x) if whole else x
    value = N(code + "0")
    G["block"] = seq("{", star(N("stmt")), opt(alt(head(value), N("choice") if loose else N("full"))), "}")
    G["full"] = alt(N("ifelse"), N("match"))
    G["choice"] = alt(N("if"), N("match"))
    G["stmt"] = alt(
        seq("let", opt("mut"), N("NAME"), opt(seq(":", N("type"))), "=", value, ";"),
        seq("let", "(", two(seq(opt("mut"), N("NAME"))), ")", "=", value, ";"),
        seq(head(value) if loose else N("place"), "=", value, ";"),
        seq(head(value), ";"), seq(N("choice") if loose else N("full"), ";"), N("choice"),
        seq("while", N(code + "1"), opt(seq("invariant", N("clauses"))), opt(seq("decreases", N("spec1"))), N("block")),
        seq("return", opt(value), ";"), seq("assert", value, ";"), seq("prove", N("spec0"), ";"))
    G["place"] = seq(N("NAME"), star(seq(".", N("NAME"))), opt(seq("[", N("expr0"), "]")))
    G["if"] = seq("if", N(code + "1"), N("block"), opt(seq("else", alt(N("block"), N("if")))))
    G["ifelse"] = seq("if", N(code + "1"), N("block"), "else", alt(N("block"), N("ifelse")))
    arms = lambda e: seq("{", star(alt(seq(N("pattern"), "=>", N("block"), opt(",")), seq(N("pattern"), "=>", e, ","))), opt(seq(N("pattern"), "=>", alt(N("block"), e))), "}")
    G["match"] = seq("match", N(code + "1"), arms(value)); 
    G["pattern"] = alt("_", seq(N("NAME"), "::", N("NAME"), opt(seq("(", N("bind"), star(seq(",", N("bind"))), opt(","), ")"))))
    G["bind"] = alt("_", seq(opt("mut"), N("NAME")))
    # `m` is `expr` or `spec`; 1 is directly in a condition, in the value of a `match` or in a measure.
    for m in ("expr", "spec"):
        for b in "01":
            n = lambda s: N(f"{s}{m}{b}")
            e = N(m + "0")
            G[m + b] = n("or") if m == "expr" else alt(seq(n("or"), opt(seq("==>", N(m + b)))), seq(alt("forall", "exists"), N("NAME"), "in", n("or"), "..", n("or"), ":", N(m + b)))
            G[f"or{m}{b}"] = seq(n("and"), star(seq("||", n("and"))))
            G[f"and{m}{b}"] = seq(n("cmp"), star(seq("&&", n("cmp"))))
            G[f"cmp{m}{b}"] = seq(n("add"), opt(seq(alt("==", "!=", "<", "<=", ">", ">="), n("add"))))
            G[f"add{m}{b}"] = seq(n("mul"), star(seq(alt("+", "-"), n("mul"))))
            G[f"mul{m}{b}"] = seq(n("as"), star(seq(alt("*", "/", "%"), n("as"))))
            G[f"as{m}{b}"] = seq(n("un"), star(seq("as", N("type"))))
            G[f"un{m}{b}"] = alt(seq(alt("-", "!"), n("un")), n("post"), *([seq("&", "mut", n("post"))] if loose else []))
            G[f"post{m}{b}"] = seq(n("prim"), star(alt(seq(".", N("NAME")), seq(".", ("plain",)), seq(".", "len", "(", ")"), seq("[", e, "]"))))
            arg = e if loose else alt(e, seq("&", "mut", N("place")))
            G[f"prim{m}{b}"] = alt(
                N("INT"), "true", "false", N("NAME"), ("group", seq("(", e, ")")), seq("(", two(e), ")"), seq(N("NAME"), "(", some(arg), ")"), seq(N("NAME"), "::", N("NAME"), opt(seq("(", e, star(seq(",", e)), opt(","), ")"))),
                seq("[", e, star(seq(",", e)), opt(","), "]"), seq("[", e, ";", e, "]"), *([seq(N("NAME"), "{", some(seq(N("NAME"), ":", e)), "}")] if b == "0" else []),
                N("if") if loose else N("ifelse"), N("match"),
                *([seq("old", "(", N("NAME"), ")"), seq("final", "(", N("NAME"), ")"), seq("permutation", "(", e, ",", e, opt(","), ")"), "result"] if m == "spec" else []))
    return G

class Reader:
    def __init__(self, G, toks): self.G, self.t, self.memo = G, toks, {}
    def ends(self, x, i):
        """All places where `x` can end that starts at `i`."""
        t = self.t
        if isinstance(x, str): return {i + 1} if i < len(t) and t[i] == x else set()
        k = x[0]
        if k == "nt":
            key = (x[1], i)
            if key not in self.memo: self.memo[key] = self.ends(self.G[x[1]], i)
            return self.memo[key]
        if k == "name": return {i + 1} if i < len(t) and re.fullmatch(r"[A-Za-z_]\w*", t[i]) and t[i] not in KEYWORDS else set()
        if k == "int": return {i + 1} if i < len(t) and re.fullmatch(r"\d\w*|b'.*'", t[i]) else set()
        if k == "plain": return {i + 1} if i < len(t) and re.fullmatch(r"0|[1-9]\d*", t[i]) else set()
        if k == "seq":
            at = {i}
            for y in x[1:]: at = {e for j in at for e in self.ends(y, j)}
            return at
        if k == "alt": return set().union(*(self.ends(y, i) for y in x[1:]))
        if k == "opt": return {i} | self.ends(x[1], i)
        if k == "not": return set() if i < len(t) and t[i] in x[1] else self.ends(x[2], i)
        if k == "group": 
            # `(&mut x)` is no value, also where the grammar is loose.
            got = self.ends(x[1], i)
            return got - ({i + 2 + max(self.ends(N("unspec0"), i + 1), default=-9) - i - 1} if i + 1 < len(t) and t[i + 1] == "&" else set())
        seen, new = {i}, [i]
        while new:
            for e in self.ends(x[1], new.pop()):
                if e not in seen: seen.add(e); new.append(e)
        return seen
def derives(G, toks): return len(toks) in Reader(G, toks).ends(N("file"), 0)

SMALL = {"type": "a", "block": "{ }", "clauses": "{ }"}
def make(G, r, x, deep):
    if isinstance(x, str): return [x]
    k = x[0]; go = lambda y: make(G, r, y, deep)
    if k == "nt":
        n = x[1]
        if deep <= 0:
            if n in SMALL: return SMALL[n].split()
            if n.startswith(("expr", "spec", "or", "and", "cmp", "add", "mul", "as", "un", "post", "prim")): return [r.choice(["a", "1", "true"])]
        return make(G, r, G[n], deep - (n in ("block", "if", "ifelse", "match", "type") or n.startswith("prim") or n.startswith("un")))
    if k == "name": return [r.choice(NAMES)]
    if k == "int": return [r.choice(INTS)]
    if k == "plain": return [r.choice("01")]
    if k == "seq": return [t for y in x[1:] for t in go(y)]
    if k == "alt": return go(r.choice(x[1:]))
    if k == "opt": return go(x[1]) if r.random() < .25 else []
    if k in ("group",): return go(x[1])
    if k == "not":
        got = go(x[2])
        return got if got[0] not in x[1] else ["a"]
    return [t for _ in range(r.choice([0] * 9 + [1, 1, 2] if len(x[1]) > 2 and x[1][0] == "seq" else [0, 0, 1, 1, 2])) for t in go(x[1])]

SPACE = [" ", " ", " ", "\n", "\t", " // a \u00e9\n", "\r\n"]
def main():
    from front import both, norm
    harness, native, seed, count = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    r = random.Random(seed)
    doc, plain, loose = grammar(False, False), grammar(False, True), grammar(True, True)
    texts, all_toks = [], []
    for _ in range(count):
        toks = [t for _ in range(r.randint(1, 2)) for t in make(plain, r, N("item"), r.randint(1, 5))]
        if len(toks) > 160: continue
        all_toks.append(toks); texts.append("".join(t + r.choice(SPACE) for t in toks))
    bad = 0
    for text, toks, (_, res) in zip(texts, all_toks, both(harness, native, texts)):
        assert derives(doc, toks) and derives(plain, toks), text
        if res[0][0] != "ok" or res[1][0] != "ok" or res[4] is None or res[4][0] != "ok": print("NOT ACCEPTED", " ".join(toks), res[1], res[4]); bad += 1
        elif norm(res[1][1]) != norm(res[4][1]): print("OTHER TREE", " ".join(toks)); bad += 1
    # Items of real programs, also as texts to change.
    real = []
    for path in sorted(glob.glob("examples/**/*.troth", recursive=True) + glob.glob("tests/run/*.troth") + glob.glob("frontend/*.troth")):
        toks = [t for t in TOKEN.findall(open(path).read()) if not t.startswith("//")]
        depth, item = 0, []
        for t in toks:
            item.append(t); depth += (t in "({[") - (t in ")}]")
            if depth == 0 and (t == ";" or t == "}" and len(item) > 1):
                real.append(item); item = []
    # A contract ends with a brace too.
    items = []
    for i in real: items.append(i) if i[0] in ("fn", "spec", "struct", "enum", "const") else items[-1].extend(i)
    items = [i for i in items if len(i) < 260]
    wrong = [i for i in items if not derives(plain, i)]
    print(len(items), "items of programs in the repository,", len(wrong), "not derived"); [print("NOT DERIVED", " ".join(i)) for i in wrong[:5]]
    all_toks += r.sample(items, min(len(items), count // 8))
    print(len(texts), "derivations,", bad, "not accepted or with two trees")
    changed = []
    for toks in all_toks:
        if len(toks) > 200: continue
        for _ in range(4):
            t = list(toks)
            for _ in range(r.choice([1, 1, 1, 2, 3])):
                i = r.randrange(len(t)); k = r.randrange(5)
                new = r.choice(t) if r.random() < .5 else r.choice(["(", ")", "{", "}", "[", "]", ",", ";", ":", ".", "=", "==", "-", "!", "&", "mut", "..", "=>", "==>", "::", "if", "else", "match", "_", "a", "1", "as", "||", "<", "forall", "old", "result", "return", "while", "let", "prove", "len", "in"])
                t[i:i + 1] = [[], [new], [t[i], new], [new, t[i]], [t[i], t[i]]][k]
                if not t: t = ["fn"]
            changed.append(t)
    bad = yes = strict = 0; odd = []
    for toks, (text, res) in zip(changed, both(harness, native, [" ".join(t) for t in changed])):
        want, got = derives(loose, toks), res[1][0] == "ok"
        yes += want
        if res[1][0] != res[4][0] or (norm(res[1][1]) != norm(res[4][1]) if got else res[1] != res[4]): print("FRONT ENDS DIFFER", text); bad += 1
        if want != got: print("DOCUMENT", want, "PARSERS", got, res[1][0], text); bad += 1
        if got and not derives(plain, toks):
            strict += 1
            if res[2][0] == "ok": odd.append(text)
    print(len(changed), "changed texts,", yes, "of them derived,", bad, "disagreements;", strict, "accepted by the parsers but not by the exact grammar, of which `troth check` accepts", len(odd))
    for t in odd[:20]: print("   ", t)
if __name__ == "__main__": main()
