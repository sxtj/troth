#!/usr/bin/env python3
"""Compares how much memory native code of two versions counts, for the random programs of refs.py, lives.py, core.py or arrays.py.

    python3 tools/limit.py --seconds 170 4 python3 research/reviews/arrays/cost.py WORK build COMMIT ..
    python3 tools/limit.py --seconds 170 4 python3 research/reviews/arrays/cost.py WORK DIR OLD [NEW]

WORK is a folder for checkouts and programs. OLD and NEW are commits that were built, and NEW is this checkout unless given. DIR has NAME.core and
NAME.calls. Prints how many calls count more bytes in all, or more at once, and programs that do: first the worst ones, then the smallest.
"""
import os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(f"{HERE}/../../..")


def build(work, commit):
    """The harness has to be inside of the version that it uses."""
    root = ROOT if commit == "here" else f"{work}/{commit}"
    if commit != "here":
        os.makedirs(f"{root}/cost", exist_ok=True)
        text = subprocess.run(["git", "-C", ROOT, "archive", commit, "crates", "Cargo.toml"], capture_output=True, check=True).stdout
        subprocess.run(["tar", "-x", "-C", root], input=text, check=True)
        for f in ("main.rs", "Cargo.toml"):
            open(f"{root}/cost/{f}", "w").write(open(f"{HERE}/cost/{f}").read().replace("../../../../crates", "../crates"))
    manifest = f"{HERE}/cost/Cargo.toml" if commit == "here" else f"{root}/cost/Cargo.toml"
    subprocess.run(["cargo", "build", "-q", "--manifest-path", manifest, "--target-dir", f"{work}/target-{commit}"], check=True)


def costs(work, commit, folder):
    exe = f"{work}/target-{commit}/debug/native-cost"
    out = subprocess.run([exe, folder, f"{work}/program-{commit}"], capture_output=True, text=True, check=True).stdout
    return [line.split("|") for line in out.splitlines()]


if __name__ == "__main__":
    work, what, *commits = sys.argv[1:]
    work = os.path.abspath(work)
    if what == "build":
        for commit in ["here", *commits]: build(work, commit)
        sys.exit()
    old, new = (costs(work, c, what) for c in (commits + ["here"])[:2])
    assert len(old) == len(new), (len(old), len(new))
    worse, count = {}, dict.fromkeys(["calls", "results differ", "more in all", "less in all", "more at once", "less at once"], 0)
    for a, b in zip(old, new):
        # NAME FUNCTION TOTAL | PEAK | RESULT
        (name, f, total), (name2, f2, total2) = a[0].split(), b[0].split()
        assert (name, f) == (name2, f2)
        before, now = (int(total), int(a[1])), (int(total2), int(b[1]))
        count["calls"] += 1
        count["results differ"] += a[2] != b[2]
        for i, how in enumerate(("in all", "at once")):
            count[f"more {how}"] += now[i] > before[i]
            count[f"less {how}"] += now[i] < before[i]
        if now[0] > before[0] or now[1] > before[1]: worse.setdefault(name, []).append((f, before, now))
    print(count)
    # The most by how many times, and then the smallest programs.
    times = lambda w: max(now / max(before, 1) for before, now in zip(w[1], w[2]))
    for key in (lambda n: -max(map(times, worse[n])), lambda n: os.path.getsize(f"{what}/{n}.core")):
        for name in sorted(worse, key=key)[:5]:
            f, before, now = max(worse[name], key=times)
            print(f"{name}.core, {os.path.getsize(f'{what}/{name}.core')} bytes, function {f}: {before[0]} bytes in all and {before[1]} at once, now {now[0]} and {now[1]}")
