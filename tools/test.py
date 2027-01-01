#!/usr/bin/env python3
"""Builds the Rust tests once, then runs every test program, clippy, rustfmt and the tests of limit.py side by side.

    python3 tools/limit.py --seconds 600 6 python3 tools/test.py

The same tests as `cargo test`, `cargo clippy` and `cargo fmt --check`, in the time of the slowest. Prints the output of
what failed, and the time of each part. Run it under limit.py, whose limit is for all parts together.
"""
import contextlib, json, os, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# The tests are about what the search finds today.
os.environ.pop("TROTH_CACHE", None)

# Parts that need much memory, up to 1.2 GB. One of them at a time, so that everything together fits into 3 GB.
LARGE = {"troth/native", "troth/serve", "troth/json", "troth/frontend", "troth/claims", "troth/hostile"}
LOCK = threading.Lock()


def run(part):
    name, command, folder = part
    with LOCK if name in LARGE else contextlib.nullcontext():
        start = time.time()
        p = subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        return name, p.returncode, time.time() - start, p.stdout


build = subprocess.run(["cargo", "test", "--no-run", "--message-format=json-render-diagnostics"], cwd=ROOT, stdout=subprocess.PIPE, text=True)
if build.returncode:
    sys.exit(build.returncode)
parts = []
for line in build.stdout.splitlines():
    m = json.loads(line)
    if m.get("executable") and m["profile"]["test"]:
        folder = os.path.dirname(m["manifest_path"])
        parts.append((f"{os.path.basename(folder)}/{m['target']['name']}", [m["executable"], "-q"], folder))
assert parts, "cargo built no tests"
parts += [
    ("doc tests", ["cargo", "test", "-q", "--doc"], ROOT),
    ("clippy", ["cargo", "clippy", "-q", "--all-targets", "--", "-D", "warnings"], ROOT),
    ("fmt", ["cargo", "fmt", "--check"], ROOT),
    ("limit.py", [sys.executable, "tools/limit_test.py"], ROOT),
]
failed = False
with ThreadPoolExecutor(len(parts)) as pool:
    for name, code, seconds, output in pool.map(run, parts):
        failed |= code != 0
        summary = [l for l in output.splitlines() if l.startswith("test result")]
        print(f"{'ok' if code == 0 else 'FAILED':6} {seconds:5.1f} s  {name:18} {' '.join(summary)}")
        if code:
            print(output)
sys.exit(failed)
