#!/usr/bin/env python3
"""Whether `unreachable-code` ever rejects code that can run.

    unreachable.py TROTH ALLOWS FIRST LAST      ALLOWS is a troth without that check

Random programs of enums/oracle.py. In each that TROTH rejects, an `assert false` goes in front of the code that it
complains about. ALLOWS must then give the same answers as before on random arguments. TROTH may only be right to reject.
"""
import os, re, sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../enums"))
from oracle import Gen, call, write

troth, allows, first, last = *sys.argv[1:3], int(sys.argv[3]), int(sys.argv[4])


def answer(path, *args):
    r = call(allows, "run", path, *args)
    # Paths and positions differ, so only the kind of fault counts.
    return r.stdout if r.returncode == 0 else "fault: " + r.stderr.strip().splitlines()[-1].split("fault: ")[-1]


def check(seed):
    n, bad = Counter(programs=1), []
    g = Gen(seed).program()
    text, files = g.text(), []
    try:
        files.append(write(text))
        r = call(troth, "check", files[0])
        found = re.search(r":(\d+):(\d+): error\[unreachable-code\]", r.stderr)
        if not found:
            n["accepted" if r.returncode == 0 else "other error"] += 1
            return n, bad
        n["rejected"] += 1
        lines = text.split("\n")
        line, col = int(found[1]) - 1, int(found[2]) - 1
        lines[line] = lines[line][:col] + "assert false; " + lines[line][col:]
        files.append(write("\n".join(lines)))
        for i, f in enumerate(g.fns):
            if not all(t[0] in ("int", "bool", "arr") for _, t, _ in f["params"]): continue
            for _ in range(8):
                args = [f"f{i}", *(g.show_value(t, g.value(t)).replace(" ", "") for _, t, _ in f["params"])]
                before, after = (answer(p, *args) for p in files)
                n["runs"] += 1
                n["runs that end in a fault"] += "fault" in before
                if before != after: bad.append(f"seed {seed}: {args}: {before} but {after}\n{chr(10).join(lines)}")
    finally:
        for p in files: os.unlink(p)
    return n, bad


total, wrong = Counter(), []
with ThreadPoolExecutor(6) as pool:
    for n, bad in pool.map(check, range(first, last)):
        total += n
        wrong += bad
for k, v in sorted(total.items()): print(f"{v:7} {k}")
for b in wrong[:3]: print(b)
print(len(wrong), "disagreements")
sys.exit(bool(wrong))
