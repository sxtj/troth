#!/usr/bin/env python3
"""Time and memory of `troth prove` for calls with many elements of one array. The limit of 32 is for one call.

    python3 tools/limit.py --seconds 100 4 python3 research/reviews/elements/growth.py ELEMENTS:CALLS..

Memory is the largest of the processes. A size is only worth trying if the one before it was fine. `v` after CALLS makes the
indices variables that `requires` keeps apart, instead of literals. `a` gives every element an array of its own. With `t`
there is one element and ELEMENTS arguments by value, which the lowering then copies. `p` is the same with a variable.
"""
import json, os, subprocess, sys, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
TROTH = os.environ.get("TROTH", f"{ROOT}/target/release/troth")


def program(n, calls, kind):
    ps = ", ".join(f"p{i}: &mut i64" for i in range(n))
    if kind in ("t", "p"):
        ps = ", ".join(f"p{i}: i64" for i in range(n)) + ", x: &mut i64"
        params, req = "mut a: [i64], mut b: i64, n: i64", "a.len() == 1"
        args = "n, " * n + ("&mut a[0]" if kind == "t" else "&mut b")
    elif kind == "a":
        params, req = ", ".join(f"mut a{i}: [i64]" for i in range(n)), ", ".join(f"a{i}.len() == 1" for i in range(n))
        args = ", ".join(f"&mut a{i}[0]" for i in range(n))
    elif kind == "v":
        params = "mut a: [i64], " + ", ".join(f"i{i}: u64" for i in range(n))
        req = ", ".join(["i0 < a.len()"] + [f"i{i} < i{i - 1}" for i in range(1, n)])
        args = ", ".join(f"&mut a[i{i}]" for i in range(n))
    else:
        params, req, args = "mut a: [i64]", f"a.len() == {n}", ", ".join(f"&mut a[{i}]" for i in range(n))
    return f"fn t({ps}) {{ }}\nfn f({params}) requires {{ {req} }} {{ {f't({args}); ' * calls} }}\n"


for size in sys.argv[1:]:
    n, calls = size.split(":")
    kind = calls[-1] if calls[-1] in "avtp" else ""
    with tempfile.NamedTemporaryFile("w", suffix=".troth") as f, open(os.devnull, "w") as null, tempfile.TemporaryFile("w+") as out:
        f.write(program(int(n), int(calls.rstrip("avtp")), kind))
        f.flush()
        start = time.time()
        p = subprocess.Popen([TROTH, "prove", f.name], stdout=out, stderr=subprocess.STDOUT)
        _, status, usage = os.wait4(p.pid, 0)
        out.seek(0)
        last = out.read().strip().splitlines()[-1].split(": ", 1)[-1]
        mb = usage.ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
        took, code = time.time() - start, os.waitstatus_to_exitcode(status)
        print(f"{size:>7}: {took:6.1f} s {mb:6.0f} MB, exit code {code}: {last[:90]}", flush=True)
