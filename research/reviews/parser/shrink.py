"""Leaves out facts of an obligation as long as 474b87d proves it and this commit doesn't. shrink.py STEPS FILE OUT"""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
steps, f, out = sys.argv[1:]
def parts(s):
    """The elements of `(a b ..)`."""
    out, depth, start = [], 0, None
    for i, c in enumerate(s[1:-1], 1):
        if c == "(":
            if depth == 0: start = i
            depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0: out.append(s[start:i + 1]); start = None
        elif depth == 0:
            if c == " ":
                if start is not None: out.append(s[start:i]); start = None
            elif start is None: start = i
    if start is not None: out.append(s[start:-1])
    return out
ob = parts(open(f).read().strip()); hyps = parts(ob[4])
def text(hs): return "(ob 0 0 hand (" + " ".join(hs) + ") " + ob[5] + " ())\n"
def lost(hs):
    with tempfile.TemporaryDirectory() as d:
        open(d + "/o", "w").write(text(hs)); res = []
        for exe in ("target/drive-old/release/drive", "target/drive/release/drive"):
            r = subprocess.run([exe, d + "/o", d + "/c", steps], capture_output=True, text=True, env={**os.environ, "THREADS": "1"}); res.append(" ok " in r.stdout)
            if exe.startswith("target/drive-old") and not res[0]: return False
        return not res[1]
assert lost(hyps)
size = max(1, len(hyps) // 4)
with ThreadPoolExecutor(6) as p:
    while size:
        again = True
        while again:
            again = False
            tries = [hyps[:i] + hyps[i + size:] for i in range(0, len(hyps), size)]
            for t, ok in zip(tries, p.map(lost, tries)):
                if ok: hyps = t; again = True; break
        size //= 2
open(out, "w").write(text(hyps)); print(len(hyps), "facts left"); print("\n".join(hyps)); print("GOAL", ob[5])
