#!/usr/bin/env python3
"""Programs with `start` and `step`, native from two versions, against `troth serve`.

    TROTHCK=.. serve.py NEW-TROTH OLD-TROTH DIR      each DIR/*.troth, as `moves.py serve DIR FIRST COUNT` writes them
"""
import collections, glob, os, subprocess, sys

new, old, folder = sys.argv[1:4]
counts = collections.Counter()
CHUNKS = [b"abc", b"Z", b"0123456789", b"~~", b"x"]


def feed(*command):
    """Each piece only after the answer to the one before, so that all programs get the same pieces. Each `step` writes something, at once."""
    p = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    out = b""
    for c in CHUNKS:
        p.stdin.write(c); p.stdin.flush()
        out += os.read(p.stdout.fileno(), 1 << 16) + b"|"
    more, err = p.communicate()
    return p.returncode, out + more, err[-200:]


for f in sorted(glob.glob(f"{folder}/*.troth")):
    exe = f[:-6]
    a = subprocess.run([new, "build", f, exe + ".new"], capture_output=True, text=True)
    if a.returncode:
        counts["rejected"] += 1
        if counts["rejected"] < 3: print(f, (a.stdout + a.stderr)[:600])
        continue
    subprocess.run([old, "build", f, exe + ".old"], capture_output=True, check=True)
    want, one, two = feed(new, "serve", f), feed(exe + ".new"), feed(exe + ".old")
    counts["programs"] += 1
    counts["with notes"] += "note: this copies" in a.stderr
    counts["bytes"] += len(want[1])
    if want != one or two != one:
        counts["WRONG"] += 1
        print("WRONG", f, want, one, two)
    os.remove(exe + ".new"); os.remove(exe + ".old")
print(dict(counts))
sys.exit(counts["WRONG"] > 0)
