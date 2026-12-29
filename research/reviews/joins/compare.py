#!/usr/bin/env python3
"""compare.py FILE NAME=TROTH:TROTHCK..: which functions of FILE each generator proves, and how long each run takes."""
import json, os, re, subprocess, sys, time

file, *tools = sys.argv[1:]
names, rows = [], {}
for tool in tools:
    name, cmd = tool.split("=")
    troth, checker = cmd.split(":")
    start = time.time()
    p = subprocess.run([troth, "prove", file, "--json"], capture_output=True, text=True, env=os.environ | {"TROTHCK": checker})
    names.append(f"{name} {time.time() - start:.2f} s")
    fs = json.loads(p.stdout or "{}").get("functions")
    if fs is None: sys.exit(f"{name}: {p.stdout[:500]} {p.stderr[:500]}")
    for f in fs:
        bad = " ".join(f"{o['kind']}:{o['line']}:{o['col']}({o.get('reason', '')})" for o in f["obligations"] if not o["proved"])
        rows.setdefault(f["name"], []).append(f"{f['status'] == 'proved'} {len(f['obligations'])} {bad}")
print(names)
for n, r in rows.items():
    if len({x.split()[0] for x in r}) > 1 or any(x.startswith("False") for x in r): print(n, *r, sep=" | ")
