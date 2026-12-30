"""Looks for arrays that the contract of `main` in frontend/parser.troth allows and that aren't the tree of the text.
    python3 out/loose.py NATIVE FITS        (out/work/frontend.exe and out/work/fits.exe, see README)
FITS is `all_fit`, whose contract is proved, so `1` means that every clause of the contract of `main` holds for a result with these arrays."""
import random, subprocess, sys
from collections import Counter, defaultdict
sys.path.insert(0, __file__.rsplit("/", 1)[0])
import cases, front
from front import OPS, Tree
native, fits = sys.argv[1:]

def trees(texts):
    """Kinds with the end, the six arrays and the texts of the tokens, for each text without an error."""
    out = subprocess.run([native], input="".join(t.encode().hex() + "\n" for t in texts), capture_output=True, text=True, check=True).stdout.splitlines()
    for t, l, p in zip(texts, out[::2], out[1::2]):
        nums = lambda s: [[int(n) for n in q.split(",") if n] for q in s.split(";")]
        k, s, e, _, _, err, _ = nums(l); q = nums(p)
        if err[0] or q[9][0]: continue
        toks = [(kind, t.encode()[x:y].decode()) for kind, x, y in zip(k, s, e) if kind > 2]
        yield t, [k for k, _ in toks] + [0], q[:6], [x for _, x in toks]
def ask(rows):
    line = lambda kind, parts: ";".join(",".join(map(str, p)) for p in [kind] + parts) + "\n"
    out = subprocess.run([fits], input="".join(line(k, p) for k, p in rows), capture_output=True, text=True, check=True).stdout.split()
    assert len(out) == len(rows); return [o == "1" for o in out]

texts = [cases.whole(c) for c in cases.CASES if len(c["text"]) < 300]
real = list(trees(texts)); assert all(ask([(k, p) for _, k, p, _ in real])), "a real tree isn't accepted"
print(len(real), "trees of the parser, all accepted")

# 1. One number changed, everywhere.
rows, what = [], []
for t, kind, parts, toks in real:
    n = len(parts[0])
    if n > 40: continue
    for field in range(6):
        for k in range(n):
            old = parts[field][k]
            values = {0, 1, k - 1, k, k + 1, n - 1, old + 1, old - 1, 2**64 - 1} if field else set(OPS)
            for v in values - {old}:
                if v < 0: continue
                new = [list(p) for p in parts]; new[field][k] = v
                rows.append((kind, new)); what.append((t, field, k, old, v, OPS.get(parts[0][k], "(node 0)")))
ok = ask(rows)
by = defaultdict(list)
for w, o in zip(what, ok):
    if o: by[w[5], "op a b c from to".split()[w[1]]].append(w)
print(len(rows), "trees with one number changed,", sum(ok), "accepted")
for (op, field), ws in sorted(by.items()):
    junk = [w for w in ws if w[4] == 2**64 - 1]
    print(f"   {op:15} {field:5} {len(ws):6}  {'any number' if junk else 'e.g. ' + str([(w[0][:60], w[2], w[3], '->', OPS.get(w[4], w[4]) if field == 'op' else w[4]) for w in ws[:2]])}")
