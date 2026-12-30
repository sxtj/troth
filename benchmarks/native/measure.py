#!/usr/bin/env python3
"""Times native programs against the same in Rust, and `troth build` on the examples.

    python3 tools/limit.py --seconds 170 4 python3 benchmarks/native/measure.py

Rust is compiled with `-O` and overflow checks. Prints tables with the median of 5 runs.
"""
import glob, os, statistics, subprocess, tempfile, time

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TROTH = f"{ROOT}/target/debug/troth"
SIZES = {"primes": ("50000000", "9000"), "sort": ("20000", "300"), "calls": ("40", "20"), "search": ("20000000", "300")}


def timed(*command, runs=5):
    times = []
    for _ in range(runs):
        start = time.time()
        out = subprocess.run(command, capture_output=True, text=True)
        times.append(time.time() - start)
        assert out.returncode == 0, (command, out.stdout, out.stderr)
    return statistics.median(times), out.stdout


with tempfile.TemporaryDirectory() as d:
    print("| Program | Input | Native | Rust | Input | `troth run` | Native |\n|---|---|---|---|---|---|---|")
    for name, (large, small) in SIZES.items():
        source = f"{ROOT}/benchmarks/native/{name}"
        timed(TROTH, "build", f"{source}.troth", f"{d}/{name}", runs=1)
        timed("rustc", "-O", "-Coverflow-checks=on", "--edition=2024", "-o", f"{d}/{name}-rs", f"{source}.rs", runs=1)
        (native, a), (rust, b) = timed(f"{d}/{name}", large), timed(f"{d}/{name}-rs", large)
        (run, x), (again, y) = timed(TROTH, "run", f"{source}.troth", small), timed(f"{d}/{name}", small)
        assert a == b and x == y, (name, a, b, x, y)
        print(f"| {name} | {large} | {native:.2f} s | {rust:.2f} s | {small} | {run * 1000:.0f} ms | {again * 1000:.1f} ms |")
    print("\n| Example | `troth prove` | `troth build` | Size |\n|---|---|---|---|")
    for source in sorted(glob.glob(f"{ROOT}/examples/*.troth")):
        name = os.path.basename(source)[:-6]
        prove = timed(TROTH, "prove", source, runs=3)[0]
        if subprocess.run([TROTH, "build", source, f"{d}/{name}"], capture_output=True).returncode:
            print(f"| {name} | {prove * 1000:.0f} ms | refused | |")
            continue
        build = timed(TROTH, "build", source, f"{d}/{name}", runs=3)[0]
        print(f"| {name} | {prove * 1000:.0f} ms | {build * 1000:.0f} ms | {os.path.getsize(f'{d}/{name}') // 1000} kB |")
