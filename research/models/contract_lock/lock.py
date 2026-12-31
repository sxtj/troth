"""lock.py NEW APPROVED OUT: NEW, and for each function of APPROVED one with the approved contract whose body only calls the new function.
The spec functions of APPROVED get other names. For an experiment: works on text that is formatted as in the examples."""
import re, sys
def blank(s):  # comments and byte literals away, same length
    return re.sub(r"//[^\n]*|b'(?:\\.|[^'\\])'", lambda m: " " * len(m[0]) if m[0][0] == "/" else "0" * len(m[0]), s)
def close(s, i):
    n = 0
    while True:
        n += (s[i] in "([{") - (s[i] in ")]}")
        i += 1
        if n == 0: return i
def items(src):
    s, out, i = blank(src), [], 0
    for m in re.finditer(r"^(spec fn|fn|struct|enum|const)\s+(\w+)", s, re.M):
        if m.start() < i: continue
        kind, name = m[1], m[2]
        if kind == "const": i = s.index(";", m.end()) + 1; out.append((kind, name, src[m.start():i], None)); continue
        if kind in ("struct", "enum"): i = close(s, s.index("{", m.end())); out.append((kind, name, src[m.start():i], None)); continue
        p = s.index("(", m.end()); q = close(s, p); j = q; head = {"params": src[p + 1:q - 1]}
        if kind == "spec fn":
            i = close(s, s.index("{", q)); out.append((kind, name, src[m.start():i], None)); continue
        r = re.compile(r"[^{]*?(?=\s*(\{|\b(requires|ensures|decreases|partial)\b))").match(s, q); head["ret"] = src[q:r.end()]; j = r.end()
        while True:
            w = re.compile(r"\s*(requires|ensures|decreases|partial)\b").match(s, j)
            if not w: break
            k = re.compile(r"\s*").match(s, w.end()).end()
            if w[1] == "decreases":
                # until the body, which starts a line
                e = re.compile(r"\n\{|\s\{").search(s, k).start()
            elif w[1] == "partial": e = w.end()
            else: e = close(s, s.index("{", k))
            head[w[1]] = src[k:e]; 
            j = e
        b = s.index("{", j)
        i = close(s, b); out.append((kind, name, src[m.start():i], head))
    return out
def params(t):
    out, n, cur = [], 0, ""
    for c in blank(t) + ",":
        if c == "," and n == 0:
            if cur.strip(): out.append(cur.strip())
            cur = ""; continue
        n += (c in "([{") - (c in ")]}"); cur += c
    return [re.match(r"(mut\s+)?(\w+)\s*:\s*(.*)", re.sub(r"\s+", " ", p), re.S).groups() for p in out]
new, old, out = sys.argv[1:4]
N, O = open(new).read(), open(old).read()
specs = [n for k, n, _, _ in items(O) if k in ("spec fn", "const")]
ren = lambda t: re.sub(r"\b(" + "|".join(specs) + r")\b", r"\1_approved", t) if specs else t
text = [N]
text += [ren(t) for k, _, t, _ in items(O) if k in ("spec fn", "const")]
have = {n for k, n, _, _ in items(N) if k == "fn"}
types = {n: re.sub(r"\s+", " ", blank(t)) for k, n, t, _ in items(N) if k in ("struct", "enum")}
for k, n, t, _ in items(O):
    if k in ("struct", "enum") and types.get(n) != re.sub(r"\s+", " ", blank(t)): print("type changed:", n)
for k, n, _, h in items(O):
    if k != "fn": continue
    if n not in have: print("missing:", n); continue
    ps = params(h["params"])
    args = ", ".join(("&mut " if t.startswith("&mut") else "") + p for _, p, t in ps)
    sig = f"fn {n}_approved({', '.join(f'{m or str()}{p}: {t}' for m, p, t in ps)}){h['ret'].rstrip()}"
    for w in ("requires", "ensures"):
        if w in h: sig += f"\n  {w} {ren(h[w])}"
    text.append(sig + f"\n{{ {n}({args}) }}")
open(out, "w").write("\n".join(text) + "\n")
