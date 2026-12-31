#!/usr/bin/env python3
"""What the order of two files changes in `prove` and `mutate`.  order.py TROTH TROTHCK PROGRAM.."""
import os, re, subprocess, sys, tempfile

troth, trothck, *paths = sys.argv[1:]
env = dict(os.environ, TROTHCK=os.path.abspath(trothck), TROTH_MEMORY_MB="1500")
for path in paths:
    text = open(path).read()
    items = [m.start() for m in re.finditer(r"^(?:fn|struct|enum|const|spec)\b", text, re.M)]
    cut = items[len(items) // 2]
    with tempfile.TemporaryDirectory() as cwd:
        open(cwd + "/a.troth", "w").write(text[:cut])
        open(cwd + "/b.troth", "w").write(text[cut:])
        for command in ("prove", "mutate"):
            out = [subprocess.run([os.path.abspath(troth), command] + f, capture_output=True, env=env, cwd=cwd, text=True).stdout for f in (["a.troth", "b.troth"], ["b.troth", "a.troth"])]
            a, b = (sorted(o.splitlines()) for o in out)
            only = [l for l in a if l not in b] + ["    now: " + l for l in b if l not in a]
            print(os.path.basename(path), command, "the same lines" if not only else f"{len(only)} lines differ")
            print("\n".join("   " + l for l in only[:6]))
