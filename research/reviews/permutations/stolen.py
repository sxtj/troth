#!/usr/bin/env python3
"""Usage: python3 stolen.py TROTH TROTHCK MERGE_SORT.troth

Gives `trothck check` the certificates of the right merge sort for wrong ones, whose claims don't hold. The exit code has to be 1 for each, and 0
for the right one. Obligations stay in the same order, because each change keeps the number of clauses.
"""
import glob, os, subprocess, sys, tempfile

troth, ck, file = sys.argv[1:]
src = open(file).read()
WRONG = {
    "twice is allowed": ("from[y] != from[x]", "from[y] <= hi"),
    "only neighbours differ": ("forall x in lo..k: forall y in lo..x: from[y] != from[x]", "forall x in lo..k: forall y in x - 1..x: lo <= y ==> from[y] != from[x]"),
    "the first of `b` for all": ("a[k] = b[j];", "a[k] = b[lo];"),
    "a position that isn't right": ("from[k] = j;", "from[k] = i;"),
    "no claim about elements": ("forall x in lo..k: a[x] == b[from[x]]", "forall x in lo..k: a[x] == a[x]"),
    "takes one twice": ("            i = i + 1;", "            i = i + 0;"),
}
env = dict(os.environ, TROTHCK=ck)
run = lambda *c: subprocess.run(c, capture_output=True, text=True, env=env)
bad = 0
with tempfile.TemporaryDirectory() as d:
    f, t = os.path.join(d, "f.troth"), os.path.join(d, "f.tree")
    open(f, "w").write(src)
    assert run(troth, "prove", f, "--evidence", os.path.join(d, "e")).returncode == 0
    certs = next(p for p in glob.glob(d + "/e/**", recursive=True) if os.path.isfile(p) and open(p, errors="replace").read(6) == "(certs")
    print("certificates with permindex:", open(certs).read().count("(permindex"))
    for name, (old, new) in {"right": ("", ""), **WRONG}.items():
        assert old == "" or src.count(old) == 1, name
        open(f, "w").write(src.replace(old, new) if old else src)
        tree = run(troth, "tree", f)
        assert tree.returncode == 0, tree.stderr
        open(t, "w").write(tree.stdout)
        r = run(ck, "check", t, certs)
        no = [l for l in r.stdout.splitlines() if not l.endswith(" ok)")]
        print(f"{name}: exit {r.returncode}, {len(no)} not accepted:", *no[:3])
        bad += r.returncode != (name != "right")
sys.exit(bad != 0)
