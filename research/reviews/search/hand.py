import subprocess, sys, glob, os, time
from concurrent.futures import ThreadPoolExecutor
steps = sys.argv[1]; files = sys.argv[2:]
def one(a):
    f, v = a; t = time.time(); env = {**os.environ, "THREADS": "1"}
    try: r = subprocess.run([f"target/drive{v}/release/drive", f, f"{f}{v}.certs", steps], capture_output=True, text=True, timeout=25, env=env)
    except subprocess.TimeoutExpired: return f"{os.path.basename(f):24}{v or ' new':5} more than 25 s"
    ok = ""
    if " ok " in r.stdout: ok = subprocess.run([os.environ["TROTHCK"], "refute", f, f"{f}{v}.certs"], capture_output=True, text=True); ok = (ok.stdout + ok.stderr).strip()[-60:]
    return f"{os.path.basename(f):24}{v or ' new':5} {' '.join(r.stdout.split()[:8])} exit {r.returncode} {ok} {r.stderr[:200]}"
with ThreadPoolExecutor(5) as p:
    for l in p.map(one, [(f, v) for f in files for v in ("", "-old")]): print(l, flush=True)
