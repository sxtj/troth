#!/usr/bin/env python3
"""Contrived programs that could cost more than before: `trothck core` (only the lowering) and `troth prove`, before and after.

    export NEW=. OLD=COPY_OF_THE_PARENT
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/cases/growth.py [NAME..]
    python3 research/reviews/cases/growth.py show NAME
"""
import os, resource, subprocess, sys, tempfile, time

NEW, OLD = (os.path.abspath(os.environ.get(n, ".")) for n in ("NEW", "OLD"))
TROTH, CK = "/target/release/troth", "/formal/.lake/build/bin/trothck"
SPECS = """spec fn pick(c: bool, x: i64, y: i64) -> i64 { if c { x } else { y } }
"""
bools = lambda k: ", ".join(f"c{i}: bool" for i in range(k))


def big(n):
    """`b{n}(x)` has 2^n uses of `x`."""
    return "spec fn b0(x: i64) -> i64 { x }\n" + "".join(f"spec fn b{i}(x: i64) -> i64 {{ b{i - 1}(x) + b{i - 1}(x) }}\n" for i in range(1, n + 1))


def more(term, plus):
    """`plus` times 100 operations on the value."""
    return "more(" * plus + term + ")" * plus


SPECS += "spec fn more(x: i64) -> i64 { x" + " + 1" * 100 + " }\n"


def prefix(k, size, plus, clauses=1):
    """k conditions that differ only at the end of a large formula, and 100 * `plus` operations on the value. `clauses` times."""
    term = more(" + ".join(f"pick(b{size}(n) < {i}, {i}, 0)" for i in range(k)), plus)
    claim = " && ".join(f"{i} <= {term} + {i}" for i in range(clauses))
    return SPECS + big(size) + f"fn f(n: i64) ensures {{ {claim} }} {{ }}\n"


def small(k, plus):
    """The same with small conditions."""
    term = more(" + ".join(f"pick(c{i}, {i}, 0)" for i in range(k)), plus)
    return SPECS + f"fn f({bools(k)}) ensures {{ 0 <= {term} }} {{ }}\n"


def same(k, size, uses):
    """The same large condition again and again."""
    term = " + ".join(f"pick(b{size}(n) < {i % k}, {i}, 0)" for i in range(uses))
    return SPECS + big(size) + f"fn f(n: i64) ensures {{ 0 <= {term} }} {{ }}\n"


def functions(k, size):
    """Lines that share nothing with the one before."""
    clause = " && ".join(f"(n < {i} || m < {i})" for i in range(size))
    return "".join(f"fn f{i}(n: i64, m: i64) requires {{ n < {i}, {clause} }} ensures {{ n < {i + 1} }} {{ }}\n" for i in range(k))


def chain(n):
    """Nested uses of n different conditions, without a sum."""
    term = "n"
    for i in range(n): term = f"pick(c{i}, {term}, {i})"
    return SPECS + f"fn f({bools(n)}, n: i64) requires {{ 0 <= n }} ensures {{ 0 <= {term} }} {{ }}\n"


def nested(n, each):
    """nested.py of the review `merged`, with one condition or with one for each call."""
    term = "n"
    for i in range(n): term = f"w(c{i if each else 0}, {term})"
    return f"spec fn w(c: bool, n: i64) -> i64 {{ if c {{ n }} else {{ n + 1 }} }}\nfn f({bools(n)}, n: i64) ensures {{ n <= {term} }} {{ }}\n"


def sums(n):
    """The sums over two indices of KNOWN_LIMITATIONS.md."""
    s = "spec fn s0(a: [u8], i: u64) -> u64 { a[i] }\n" + "".join(f"spec fn s{k}(a: [u8], i: u64) -> u64 {{ s{k - 1}(a, i) + s{k - 1}(a, i + 1) }}\n" for k in range(1, n + 1))
    return s + f"fn f(a: [u8], i: u64) requires {{ i + {n} < a.len() }} ensures {{ s{n}(a, i) >= 0 }} {{ }}\n"


PROGRAMS = {
    "prefix-6-8-1": lambda: prefix(6, 8, 1), "prefix-4-9-6": lambda: prefix(4, 9, 6), "prefix-2-9-6-8": lambda: prefix(2, 9, 6, 8), "prefix-3-9-9-2": lambda: prefix(3, 9, 9, 2),
    "small-10-0": lambda: small(10, 0), "small-10-1": lambda: small(10, 1), "small-8-5": lambda: small(8, 5), "small-9-3": lambda: small(9, 3),
    "same-1-8-6": lambda: same(1, 8, 6), "same-2-8-6": lambda: same(2, 8, 6),
    "functions-300-100": lambda: functions(300, 100), "functions-2000-10": lambda: functions(2000, 10), "chain-12": lambda: chain(12),
    "nested-10-same": lambda: nested(10, False), "nested-10-each": lambda: nested(10, True), "sums-10": lambda: sums(10), "sums-11": lambda: sums(11),
}


def timed(cmd, ck=None):
    """Seconds of CPU, seconds, exit code, output."""
    before, start = resource.getrusage(resource.RUSAGE_CHILDREN), time.monotonic()
    out = subprocess.run(cmd, capture_output=True, text=True, env={**os.environ, "TROTHCK": ck or ""})
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    return after.ru_utime - before.ru_utime, time.monotonic() - start, out


if __name__ == "__main__":
    if sys.argv[1:2] == ["show"]: sys.exit(print(PROGRAMS[sys.argv[2]]()))
    dir = tempfile.mkdtemp(prefix="growth")
    print(f"{'':20}{'core before':>12}{'now':>8}{'  prove before':>14}{'now':>8}  obligations, exit codes")
    for name in sys.argv[1:] or PROGRAMS:
        path = f"{dir}/{name}.troth"
        open(path, "w").write(PROGRAMS[name]())
        tree = subprocess.run([NEW + TROTH, "tree", path], capture_output=True, text=True)
        if tree.returncode:
            print(f"{name:20}{tree.stderr.splitlines()[0][-100:]}")
            continue
        open(path + ".tree", "w").write(tree.stdout)
        core = [min(timed([d + CK, "core", path + ".tree"])[1] for _ in range(3)) for d in (OLD, NEW)]
        row, notes = [], []
        for d in (OLD, NEW):
            _, s, out = timed([d + TROTH, "prove", path], d + CK) if not os.environ.get("CORE") else (0, 0, None)
            row.append(s)
            if out: notes.append(f"{(out.stdout or out.stderr).splitlines()[-1][len(path) + 2:]} ({out.returncode})")
        print(f"{name:20}{core[0]:12.2f}{core[1]:8.2f}{row[0]:14.2f}{row[1]:8.2f}  {'; '.join(notes)}", flush=True)
