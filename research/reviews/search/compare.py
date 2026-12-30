"""compare.py OBS [STEPS]: runs the new and the old search on OBS, checks every certificate with trothck, and says what differs."""
import subprocess, sys, os
from concurrent.futures import ThreadPoolExecutor
obs = sys.argv[1]; steps = sys.argv[2:3]
def run(v):
    exe = {"new": "target/drive/release/drive", "old": "target/drive-old/release/drive", "again": "target/drive/release/drive"}[v]
    env = {**os.environ, "THREADS": "3" if v != "again" else "1"}
    r = subprocess.run([exe, obs, f"{obs}.{v}.certs", *steps], capture_output=True, text=True, env=env)
    if r.returncode: print(v, "EXIT", r.returncode, r.stderr[-500:]); sys.exit(1)
    c = subprocess.run([os.environ["TROTHCK"], "refute", obs, f"{obs}.{v}.certs"], capture_output=True, text=True)
    if c.returncode: print(v, "trothck", c.returncode, c.stderr[-300:]); sys.exit(1)
    return [l.split() for l in r.stdout.splitlines()], [l.rstrip(")").split()[-1] for l in c.stdout.splitlines()], r.stderr
with ThreadPoolExecutor(2) as p: (new, vn, en), (old, vo, _) = p.map(run, ["new", "old"])
lines = [l for l in open(obs) if l.strip()]
from collections import Counter
print("new", Counter(r[1] for r in new), "| old", Counter(r[1] for r in old))
if en: print("stderr", en[:600])
bad = [i for i, r in enumerate(new) if r[1] == "ok" and vn[i] != "ok"]; badold = [i for i, r in enumerate(old) if r[1] == "ok" and vo[i] != "ok"]
lost = [i for i in range(len(new)) if old[i][1] == "ok" and new[i][1] != "ok"]; won = [i for i in range(len(new)) if new[i][1] == "ok" and old[i][1] != "ok"]
print(f"{len(new)} obligations, certificates refused by trothck: new {bad[:9]} old {badold[:9]}; lost {len(lost)} {lost[:9]}, won {len(won)}")
col = lambda j: [int(r[j]) for r in new]
print("goal.rs: tried", sum(col(4)), "found", sum(col(5)), "refused", sum(col(6)), "too large", sum(col(7)))
top = steps and int(steps[0]) or 10**8
print(f"most steps {max(col(3)) / top:.3f} of the limit; most ms new {max(col(2))} old {max(int(r[2]) for r in old)}; sum ms new {sum(col(2))} old {sum(int(r[2]) for r in old)}")
slow = sorted(range(len(new)), key=lambda i: -int(new[i][2]))[:3]; print("slowest new", [(i, *new[i][1:8]) for i in slow])
ratio = max(range(len(new)), key=lambda i: int(new[i][2]) * 10**6 / (int(new[i][3]) + 10**5)); print("most time for a step", ratio, new[ratio][1:8])
for i in lost[:3]: print("LOST", lines[i][:1500], new[i], old[i])
