"""both.py TROTH ARG FILE..: builds each program with and without the pass (KEEP_ALL is an addition to the copy), and prints time, memory and exit code."""
import os, subprocess, sys, time, tempfile
from concurrent.futures import ThreadPoolExecutor
troth, arg, *files = sys.argv[1:]
def one(f):
    out = [os.path.basename(f)]
    with tempfile.TemporaryDirectory() as d:
        for v, env in (("without", {"KEEP_ALL": "1"}), ("with", {})):
            b = subprocess.run([troth, "build", f, f"{d}/{v}"], capture_output=True, text=True, env={**os.environ, **env})
            if b.returncode: out.append(f"{v}: not built, {b.returncode}: {(b.stdout + b.stderr)[-300:]}"); continue
            t = time.time()
            try: r = subprocess.run(["/usr/bin/time", "-l", f"{d}/{v}", *arg.split()], capture_output=True, text=True, timeout=20)
            except subprocess.TimeoutExpired: out.append(f"{v}: more than 20 s"); continue
            peak = next(int(l.split()[0]) for l in r.stderr.splitlines() if "maximum resident" in l) // 10**6
            out.append(f"{v}: {time.time() - t:.2f} s, {peak} MB, exit {r.returncode}, {r.stdout.strip()[:60]}")
    return "\n   ".join(out)
with ThreadPoolExecutor(3) as p:
    for line in p.map(one, files): print(line, flush=True)
