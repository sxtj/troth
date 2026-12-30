"""reports.py NEW OLD FILE..: what `troth prove` prints, as text and as JSON, and the evidence, for two versions of troth."""
import os, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
new, old, *files = sys.argv[1:]
def all_of(t, f):
    with tempfile.TemporaryDirectory() as d:
        a = subprocess.run([t, "prove", f, "--json", "--evidence", d + "/e"], capture_output=True, text=True)
        b = subprocess.run([t, "prove", f], capture_output=True, text=True)
        e = {}
        for root, _, names in os.walk(d + "/e"):
            for n in names: e[os.path.relpath(root + "/" + n, d)] = open(root + "/" + n, errors="replace").read()
        return {"json": (a.returncode, a.stdout, a.stderr), "text": (b.returncode, b.stdout, b.stderr), **e}
def one(f):
    x, y = all_of(new, f), all_of(old, f)
    return f, [k for k in sorted({*x, *y}) if x.get(k) != y.get(k)], x["text"][0], x, y
same = 0; codes = {}
with ThreadPoolExecutor(3) as p:
    for f, diff, code, x, y in p.map(one, files):
        codes[code] = codes.get(code, 0) + 1
        if not diff: same += 1; continue
        print("DIFFERS", f, diff)
        for k in diff[:2]:
            a, b = str(x.get(k)).replace("\\n", "\n").splitlines(), str(y.get(k)).replace("\\n", "\n").splitlines()
            for l in [("new", l[:260]) for l in a if l not in b][:3] + [("old", l[:260]) for l in b if l not in a][:3]: print("   ", k, *l)
print(same, "the same, exit codes", codes)
