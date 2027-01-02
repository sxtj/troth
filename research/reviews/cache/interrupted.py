#!/usr/bin/env python3
"""Stops troth while it writes a large cache, and lets a write fail half-way. interrupted.py TROTH CACHE DIRECTORY, under limit.py."""
import glob, hashlib, os, signal, subprocess, sys, time

troth, real, d = sys.argv[1:]
root = os.getcwd()
os.makedirs(d, exist_ok=True)
cache = os.path.join(d, "cache")
new = open(f"{root}/examples/binary_search.troth").read()
text = open(real).read()
left = killed = bad = 0
for i in range(40):
    open(cache, "w").write(text)
    # Something new each time, so that it is written.
    program = os.path.join(d, "p.troth")
    open(program, "w").write(new + f"fn more(x: i64) -> i64 requires {{ x < {i} }} ensures {{ result < {i + 7} }} {{ x }}\n")
    p = subprocess.Popen([troth, "prove", program], env={**os.environ, "TROTH_CACHE": cache}, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    temp = f"{cache}.{p.pid}"
    while p.poll() is None and not os.path.exists(temp):
        time.sleep(0.0002)
    time.sleep(i * 0.0003)
    p.send_signal(signal.SIGKILL if i % 2 else signal.SIGINT)
    p.communicate()
    killed += p.returncode < 0
    left += os.path.exists(temp)
    r = subprocess.run([troth, "prove", program], env={**os.environ, "TROTH_CACHE": cache}, capture_output=True, text=True)
    bad += r.returncode != 0
    if os.path.exists(temp):
        size = os.path.getsize(temp)
        os.remove(temp)
print(f"{killed} of 40 stopped while they wrote or just after, {left} left CACHE.PID behind, {bad} bad runs after that")

# A limit on the size of a file, below that of the cache. The signal is ignored, so writing fails.
open(cache, "w").write(text)
before = hashlib.sha256(text.encode()).hexdigest()
open(program, "w").write(new + "fn more(x: i64) -> i64 requires { x < 99 } ensures { result < 1234 } { x }\n")
r = subprocess.run(["bash", "-c", "trap '' XFSZ; ulimit -f 4000; exec \"$0\" prove \"$1\"", troth, program],
                   env={**os.environ, "TROTH_CACHE": cache}, capture_output=True, text=True)
same = hashlib.sha256(open(cache, "rb").read()).hexdigest() == before
print(f"writing fails: exit {r.returncode}, {r.stderr.strip()[-80:]!r}, the cache is as before: {same}, files: {sorted(os.listdir(d))}")
