"""Runs the texts of cases.py through both front ends and compares each with the document, and them with each other.
    python3 out/front.py HARNESS NATIVE     (target/review2/release/front, and what `front build frontend NATIVE` made)"""
import re, subprocess, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import cases

SRC = open(__file__.rsplit("/", 2)[0] + "/frontend/parser.troth").read()
CONST = {n: v for n, v in re.findall(r"const (\w+): u8 = (\d+);", SRC)}
NODES = SRC.split("// Operators of nodes.")[1].split("// Errors.")[0]
OPS = {int(v): n for n, v in re.findall(r"const (\w+): u8 = (\d+);", NODES)}
ERR = dict([("1", "syntax"), ("2", "const-value"), ("3", "nesting-too-deep"), ("4", "mut-position"), ("5", "chained-comparison"), ("6", "unknown-method"), ("7", "wrong-arg-count"), ("8", "too-long"), ("9", "WRONG_TREE")])
LEX = {v: k for k, v in re.findall(r"const (CONTROL|UNEXPECTED|BAD_BYTE|BAD_NUMBER|TOO_LARGE): u8 = (\d+);", open(__file__.rsplit("/", 2)[0] + "/frontend/lexer.troth").read())}
LEXCODE = dict(CONTROL="control-character", UNEXPECTED="unexpected-character", BAD_BYTE="bad-byte", BAD_NUMBER="bad-number", TOO_LARGE="literal-out-of-range")

def value(t):
    if t.startswith("b'"): t = t[2:-1]; return ord(t) if len(t) == 1 else {"n": 10, "t": 9, "r": 13, "0": 0, "\\": 92, "'": 39}[t[1]]
    t = t.replace("_", ""); return int(t[2:], 16) if t.startswith("0x") else int(t)

class Tree:
    """The arrays of the parser in Troth, read by the comments in its header only."""
    def __init__(self, toks, parts): self.t, (self.op, self.a, self.b, self.c, self.f, self.to) = toks, parts
    def text(self, k): return "".join(self.t[self.f[k]:self.to[k]])
    def list(self, k):
        out = []
        while k: out.append(self.a[k]); k = self.b[k]
        return out[::-1]
    def es(self, k): return "".join(" " + self.e(x) for x in self.list(k))
    def ty(self, k):
        o = OPS[self.op[k]]
        if o == "A_TYPE": return self.t[self.f[k]]
        if o == "AN_ARRAY_TYPE": return f"[{self.ty(self.a[k])}]"
        ts = [self.ty(x) for x in self.list(self.a[k])]
        return ts[0] if len(ts) == 1 else f"({', '.join(ts)})"
    def names(self, k): return ["mut " + self.t[self.f[x] + 1] if self.t[self.f[x]] == "mut" else self.t[self.f[x]] for x in self.list(k)]
    def e(self, k):
        o, a, b, c, f, t, T = OPS[self.op[k]], self.a[k], self.b[k], self.c[k], self.f[k], self.to[k], self.t
        if o == "AN_INT": return str(value(T[f]))
        if o in ("A_BOOL", "A_NAME", "A_RESULT"): return T[f]
        if o in ("AN_OLD", "A_FINAL"): return f"({T[f]} {T[f + 2]})"
        if o == "A_GROUP": return self.e(a)
        if o == "A_CALL": return f"(call {T[f]}{self.es(a)})"
        if o == "A_STRUCT": return f"(struct {T[f]}" + "".join(f" {T[self.f[x]]}={self.e(self.a[x])}" for x in self.list(a)) + ")"
        if o == "A_VARIANT": return f"(var {T[f]}::{T[f + 2]}{self.es(a)})"
        if o in ("A_TUPLE", "AN_ARRAY", "A_PERMUTATION"): return f"({dict(A_TUPLE='tuple', AN_ARRAY='array', A_PERMUTATION='permutation')[o]}{self.es(a)})"
        if o == "A_FILL": return f"(fill {self.e(a)} {self.e(b)})"
        if o == "AN_IF": return f"(if {self.e(a)} {self.bl(b)}" + (" " + self.bl(c) if c else "") + ")"
        if o == "A_MATCH":
            return f"(match {self.e(a)}" + "".join(" (" + (self.pat(self.a[x]) if self.a[x] else "_") + " " + self.bl(self.b[x]) + ")" for x in self.list(b)) + ")"
        if o in ("A_FIELD", "A_COMPONENT"): return f"(. {self.e(a)} {T[t - 1]})"
        if o == "AN_INDEX": return f"(idx {self.e(a)} {self.e(b)})"
        if o == "A_LENGTH": return f"(len {self.e(a)})"
        if o in ("A_MINUS", "A_NOT", "A_BORROW"): return f"({dict(A_MINUS='-', A_NOT='!', A_BORROW='&mut')[o]} {self.e(a)})"
        if o == "AN_AS": return f"(as {self.e(a)} {self.ty(b)})"
        if o == "A_QUANTIFIER": return f"({T[f]} {T[f + 1]} {self.e(a)} {self.e(b)} {self.e(c)})"
        return f"({T[self.to[a]]} {self.e(a)} {self.e(b)})"
    def pat(self, k): ns = self.names(self.a[k]); return f"{self.t[self.f[k]]}::{self.t[self.f[k] + 2]}" + (f"({', '.join(ns)})" if ns else "")
    def bl(self, k):
        if OPS[self.op[k]] != "A_BLOCK": return self.e(k)
        return "{" + " ".join([self.s(x) for x in self.list(self.a[k])] + ([f"-> {self.e(self.b[k])}"] if self.b[k] else [])) + "}"
    def s(self, k):
        o, a, b, c = OPS[self.op[k]], self.a[k], self.b[k], self.c[k]
        if o == "A_LET": ns = self.names(a); return f"(let {ns[0] if len(ns) == 1 else '(' + ', '.join(ns) + ')'}{':' + self.ty(b) if b else ''} {self.e(c)})"
        if o == "AN_ASSIGNMENT": return f"(= {self.e(a)} {self.e(b)})"
        if o in ("A_VALUE", "A_BRANCH"): return f"({';' if o == 'A_VALUE' else 'stmt'} {self.e(a)})"
        if o == "A_WHILE":
            inv, _, dec = self.clauses(b); return f"(while {self.e(a)}{f' inv({inv})' if inv else ''}{f' dec({dec})' if dec else ''} {self.bl(c)})"
        return f"({dict(A_RETURN='return', AN_ASSERT='assert', A_PROVE='prove')[o]}{' ' + self.e(a) if a else ''})"
    def clauses(self, k):
        inv, ens, dec = self.a[k], self.b[k], self.c[k]
        j = lambda x: ", ".join(self.e(y) for y in self.list(self.a[x])) if x else ""
        return j(inv), j(ens), self.e(self.a[dec]) if dec else ""
    def file(self):
        out = ""
        for x in self.list(self.a[-1]):
            if OPS[self.op[x]] == "A_FUNCTION": out += f"fn {self.t[self.f[x] + 1]} req({self.clauses(self.b[x])[0]}) {self.bl(self.c[x])} "
        return out

def both(harness, native, texts):
    """For each text: (Rust lexer, Rust parser, `check`, Troth lexer, Troth parser), each `(code, start)` or `("ok", ..)`."""
    lines = "".join(t.encode().hex() + "\n" for t in texts)
    rust = subprocess.run([harness, "texts"], input=lines, capture_output=True, text=True, check=True).stdout.splitlines()
    troth = subprocess.run([native], input=lines, capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(rust) == len(texts) and len(troth) == 2 * len(texts)
    for text, r, l, p in zip(texts, rust, troth[::2], troth[1::2]):
        out = []
        for part in r.split("\t"): w = part.split(" ", 1); out.append(("ok", w[1] if len(w) > 1 else "") if w[0] == "ok" else (w[0], int(w[1].split()[0])))
        b = text.encode()
        nums = lambda s: [[int(n) for n in q.split(",") if n] for q in s.split(";")]
        k, s, e, _, _, err, at = nums(l)
        spans = [(x, y) for kind, x, y in zip(k, s, e) if kind > 2]
        if err[0]: out += [(LEXCODE[LEX[str(err[0])]], at[0]), None]
        else:
            out.append(("ok", ",".join(f"{x}-{y}" for x, y in spans + [(len(b), len(b))])))
            q = nums(p); toks = [b[x:y].decode() for x, y in spans]
            out.append((ERR[str(q[9][0])], (spans + [(len(b), len(b))])[q[10][0]][0]) if q[9][0] else ("ok", Tree(toks, q[:6]).file()))
        yield text, out

def norm(t): return re.sub(r"(?<![\w.])-(\d+)", r"(- \1)", re.sub(r"b'(\\.|[^\\])'", lambda m: str(value(m[0])), t)) if t is not None else None
def tree_of(kind, got):
    """The part that the wrapper stands around."""
    got = got.rstrip()
    if kind == "X": return re.fullmatch(r"fn f req\(\) \{\(let z (.*)\)\}", got, re.S)[1]
    if kind == "S": return re.fullmatch(r"fn f req\((.*)\) \{\}", got, re.S)[1]
    return re.fullmatch(r"fn f req\(\) (.*)", got, re.S)[1]
def place(text, byte): before = text.encode()[:byte].decode(); return f"{before.count(chr(10)) + 1}:{len(before.rsplit(chr(10), 1)[-1]) + 1}"

def main():
    harness, native = sys.argv[1:]
    C = cases.CASES; texts = [cases.whole(c) for c in C]
    differ, bad, count = 0, [], 0
    for c, (text, (rl, rp, chk, tl, tp)) in zip(C, both(harness, native, texts)):
        show = repr(c["text"][:90])
        if rl[0] == "ok" and tl != rl or rl[0] != "ok" and tl != rl: print("LEXERS DIFFER", show, rl, tl); differ += 1
        if tp is not None and (tp[0] != rp[0] or (norm(tp[1]) != norm(rp[1]) if rp[0] == "ok" else tp[1] != rp[1])): print("PARSERS DIFFER", show, rp, tp); differ += 1
        phase = "lex" if rl[0] != "ok" else "syn" if rp[0] != "ok" else "late" if chk[0] != "ok" else "ok"
        code = chk[0]; want, _, wcode = c["expect"].partition(":")
        fine = dict(lex=phase == "lex", syn=phase == "syn", par=phase in ("ok", "late"), ok=phase == "ok", late=phase == "late", bad=phase != "ok")
        if want == "?": print("UNSETTLED", c["kind"], show, "->", phase, code, "|", rp[1].strip() if rp[0] == "ok" and c["kind"] != "F" else "", "|", c["note"]); continue
        count += 1
        if not fine[want] or wcode and wcode != code: print("NOT AS THE DOCUMENT SAYS", c["kind"], show, "expected", c["expect"], "got", phase, code, "|", c["note"]); continue
        if c["tree"] is not None:
            for who, p in (("rust", rp), ("troth", tp)):
                got = norm(tree_of(c["kind"], p[1])); w = norm(c["tree"]).replace(" inv()", "")
                if got != w: print("OTHER TREE", who, show, "\n   expected", w, "\n   got     ", got)
        if c["at"] and place(text, rl[1] if phase == "lex" else rp[1]) != c["at"]: print("OTHER PLACE", show, "expected", c["at"], "got", place(text, rl[1] if phase == "lex" else rp[1]), code)
    print(count, "settled texts,", differ, "differences between the front ends")
    # Nesting: the largest n that each accepts.
    for what, f, n, why in cases.LEVELS:
        texts = [f(i) for i in range(1, 260)]
        res = list(both(harness, native, texts))
        r = [x[1][1][0] for x in res]; t = [x[1][4][0] for x in res]
        assert r == t, what
        most = max(i + 1 for i, x in enumerate(r) if x == "ok"); assert set(r[most:]) == {"nesting-too-deep"}, (what, set(r[most:]))
        print("LEVELS", what, "document:", n, "both front ends:", most, "" if n == most else "<-- " + why)
if __name__ == "__main__": main()
