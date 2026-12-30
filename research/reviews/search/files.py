"""files.py TROTH: a `trothck` that goes wrong, a full disk, and `troth` that is stopped. Nothing may count as verified, and no file may stay."""
import os, resource, signal, subprocess, sys, tempfile, time
troth = os.path.abspath(sys.argv[1]); here = os.path.dirname(os.path.abspath(__file__)); real = os.environ["TROTHCK"]
good = os.path.abspath("examples/sort.troth")
def left(d): return sorted(n for n in os.listdir(d) if n.startswith("troth"))
def run(name, env, args=None, before=None, stop=None, want=(2,)):
    with tempfile.TemporaryDirectory() as d:
        e = {**os.environ, "TMPDIR": d, "REAL": real, "COUNT": d + "/count", "TROTH_SECONDS": "8", **env}
        t = time.time(); p = subprocess.Popen([troth, *(args or ["prove", good])], env=e, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, preexec_fn=before)
        if stop: time.sleep(stop[0]); mid = left(d); p.send_signal(stop[1])
        out, err = p.communicate(); time.sleep(.5 if stop else 0)
        ok = "BAD " if p.returncode not in want or left(d) or (": verified, trothck" in out and 0 not in want) else "ok  "
        print(ok, f"{name:22} exit {p.returncode}, {time.time() - t:.1f} s, left {left(d)}, {(err.strip().splitlines() or out.strip().splitlines() or [''])[-1].replace(good, 'F')[:150]}" + (f" (had {mid})" if stop else ""), flush=True)
run("right", {}, want=(0,))
F = {"TROTHCK": here + "/faulty.py"}
run("fine", {**F, "MODE": "fine"}, want=(0,))
for m in "half-line half-lines nothing half-dies all-dies all-exit1 twice swapped easier not-utf8 sleeps closes".split(): run(m, {**F, "MODE": m}, want=(1, 2))
run("no-newline", {**F, "MODE": "no-newline"}, want=(0,))
for m in "half-line half-dies not-utf8 all-exit1".split(): run("second-" + m, {**F, "MODE": "second-" + m}, want=(2,))
C = "half-line half-lines nothing half-dies all-dies all-exit1 twice not-utf8 sleeps".split()
for m in C: run("check-" + m, {**F, "MODE": "check-" + m}, want=(1, 2))
bad = os.path.join(here, "programs", "looks-28-3.troth")  # not verified: `check` rejects one obligation and exits with 1
for m in ["fine", "exit0", "all-ok", *C]: run("rejected-" + m, {**F, "MODE": "check-" + m}, args=["prove", bad], want=(1, 2))
for m in ("endless", "endless-line"): run(m, {**F, "MODE": m, "TROTH_MEMORY_MB": "100"})
def small(n):
    def f(): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (n, n))
    return f
for n in (0, 100, 5000, 20000, 60000, 200000, 1000000): run(f"files up to {n}", {}, before=small(n), want=(0, 2) if n >= 60000 else (2,))
run("no temporary folder", {"TMPDIR": "/nonexistent"})
for s in (signal.SIGKILL, signal.SIGINT, signal.SIGTERM): run(f"stopped by {s.name}", {**F, "MODE": "sleeps"}, stop=(1.5, s), want=(-s,))
