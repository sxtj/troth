"""hand.py STEPS SECONDS FILE..: each obligation with the search of this commit and of 474b87d. Prints time, and what trothck says about a certificate."""
import subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
steps, limit = sys.argv[1], float(sys.argv[2]); files = sys.argv[3:]
EXE = {"new": "target/drive/release/drive", "old": "target/drive-old/release/drive"}
def one(f):
    out = os.path.basename(f)[:-4].ljust(20)
    for v, exe in EXE.items():
        t = time.time()
        try: r = subprocess.run([exe, f, f"{f}.{v}.certs", steps], capture_output=True, text=True, timeout=limit, env={**os.environ, "THREADS": "1"})
        except subprocess.TimeoutExpired: out += f" | {v}: MORE THAN {limit:.0f} s"; continue
        ok = ""
        if " ok " in r.stdout: c = subprocess.run([os.environ["TROTHCK"], "refute", f, f"{f}.{v}.certs"], capture_output=True, text=True); ok = "trothck: " + (c.stdout + c.stderr).strip()[-8:]
        out += f" | {v}: {' '.join(r.stdout.split()[1:3])} ms {'' if r.returncode == 0 else 'EXIT ' + str(r.returncode) + r.stderr[-200:]} {ok}"
    return out
with ThreadPoolExecutor(5) as p:
    for l in p.map(one, files): print(l, flush=True)
