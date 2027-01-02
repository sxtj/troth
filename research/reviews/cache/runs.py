#!/usr/bin/env python3
"""Runs commands one after the other, each under limits of its own, and prints what each one took. Run it under limit.py.

    runs.py SECONDS GB < LINES      each line is NAME | SHELL COMMAND
"""
import json, os, subprocess, sys, tempfile

limit = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../tools/limit.py")
log = tempfile.mktemp()
for line in sys.stdin:
    name, command = line.strip().split("|", 1)
    r = subprocess.run([sys.executable, limit, "--seconds", sys.argv[1], "--log", log, sys.argv[2], "sh", "-c", command],
                       capture_output=True, text=True, errors="replace")
    end = json.loads(open(log).read().splitlines()[-1])
    last = (r.stdout.strip().splitlines() or [""])[-1][:150]
    err = " / ".join(l[:160] for l in r.stderr.strip().splitlines()[:3])
    print(f"{name.strip()}: exit {end['code']} ({end['reason']}), {end['seconds']} s, {end['peak_mb']} MB | {last} | {err}", flush=True)
os.path.exists(log) and os.remove(log)
