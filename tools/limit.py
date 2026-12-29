#!/usr/bin/env python3
"""limit.py GIGABYTES COMMAND..: runs a command and kills everything it started once that uses more memory together.

macOS ignores `ulimit -v`, and `trothck` has no limit of its own. If `troth` is killed, `trothck` runs on, so whatever is
left of the process group is killed at the end too.
"""
import os, signal, subprocess, sys, time

limit = float(sys.argv[1]) * 2**20  # in KB, like `ps`
child = subprocess.Popen(sys.argv[2:], start_new_session=True)


def kill():
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


try:
    while child.poll() is None:
        rows = subprocess.run(["ps", "-axo", "pgid=,rss="], capture_output=True, text=True).stdout.split("\n")
        used = sum(int(r[1]) for r in map(str.split, rows) if len(r) == 2 and int(r[0]) == child.pid)
        if used > limit:
            kill()
            sys.exit(f"limit.py: killed at {used / 2**20:.1f} GB: {' '.join(sys.argv[2:])[:200]}")
        time.sleep(0.2)
finally:
    kill()
sys.exit(child.returncode if child.returncode >= 0 else 128 - child.returncode)
