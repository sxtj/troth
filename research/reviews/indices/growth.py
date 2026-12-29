#!/usr/bin/env python3
"""Large contracts on both versions: does the program still compile, how large is its tree, and how long does `prove` take?

    python3 tools/limit.py --seconds 300 4 python3 research/reviews/indices/growth.py [NAME..]
"""
import os, subprocess, sys, tempfile, time

TROTH, OLD = os.environ["TROTH"], os.environ["OLD"]
SECONDS = 25
os.environ["TROTH_MEMORY_MB"] = "1500"


def nested(open, inner, close, n):
    return open * n + inner + close * n


def specs(n, body, last):
    """n spec functions, each the body with the one before as F."""
    out = f"spec fn s0(a: [u8], i: u64) -> u64 {{ {last} }}\n"
    for k in range(1, n):
        out += f"spec fn s{k}(a: [u8], i: u64) -> u64 {{ {body.replace('F', f's{k - 1}')} }}\n"
    return out


ENUM = "enum E { A(u64), B(u64), C }\n"
PROGRAMS = {}
for n in (20, 60, 120, 180):
    PROGRAMS[f"{n} && of indices"] = "fn f(a: [u8]) requires { a.len() > 200 && " + " && ".join(f"a[{i}] >= 0" for i in range(n)) + " } { }"
    PROGRAMS[f"{n} clauses of indices"] = "fn f(a: [u8]) requires { a.len() > 200, " + ", ".join(f"a[{i}] >= 0" for i in range(n)) + " } { }"
    PROGRAMS[f"{n} ==> to the right"] = "fn f(a: [u8]) requires { a.len() > 200 } ensures { " + " ==> ".join(f"a[{i}] >= 0" for i in range(n)) + " } { }"
    PROGRAMS[f"{n} || of indices"] = "fn f(a: [u8]) requires { a.len() > 200 } ensures { " + " || ".join(f"a[{i}] >= 0" for i in range(n)) + " } { }"
    PROGRAMS[f"{n} else if"] = "fn f(a: [u8]) requires { a.len() > 200 } ensures { " + "".join(f"if a[{i}] == 7 {{ true }} else {{ " for i in range(n // 2)) + "true" + " }" * (n // 2) + " } { }"
    PROGRAMS[f"{n} + of indices"] = "fn f(a: [u8]) requires { a.len() > 200 } ensures { " + " + ".join(f"a[{i}]" for i in range(n)) + " >= 0 } { }"
    PROGRAMS[f"{n} calls in calls, no index"] = "spec fn s(x: u64) -> u64 { x + 1 }\nfn f(x: u64) ensures { " + nested("s(", "x", ")", n) + " >= 0 } { }"
for n in (4, 8, 12, 16, 40):
    PROGRAMS[f"{n} indices in indices"] = "fn f(a: [u8]) requires { a.len() > 255 } ensures { " + nested("a[", "0", "]", n) + " >= 0 } { }"
    PROGRAMS[f"{n} matches in values"] = ENUM + "fn f(a: [u8], e: E) requires { a.len() == 0 } ensures { match " + nested("(match ", "e", " { E::A(_) => E::B(1), E::B(k) => E::A(k), E::C => E::C })", n) + " { E::A(k) => k < a.len() ==> a[k] >= 0, _ => true } } { }"
for n in range(10, 15):
    PROGRAMS[f"{n} spec fns, each twice"] = specs(n, "F(a, i) + F(a, i)", "a[i]") + f"fn f(a: [u8], i: u64) requires {{ i < a.len() }} ensures {{ s{n - 1}(a, i) >= 0 }} {{ }}"
for n in range(10, 20):
    PROGRAMS[f"{n} spec fns, each twice, no index"] = specs(n, "F(a, i) + F(a, i)", "i") + f"fn f(a: [u8], i: u64) requires {{ i < a.len() }} ensures {{ s{n - 1}(a, i) >= 0 }} {{ }}"
for n in (20, 60, 120, 180):
    small = "spec fn small(a: [u8], i: u64) -> bool { " + " && ".join(f"i + {j} != 1000" for j in range(25)) + " && (i < a.len() ==> a[i] >= 0) }\n"
    PROGRAMS[f"{n} && of calls"] = small + "fn f(a: [u8]) requires { " + " && ".join(f"small(a, {i})" for i in range(n)) + " } { }"
    PROGRAMS[f"{n} clauses of calls"] = small + "fn f(a: [u8]) requires { " + ", ".join(f"small(a, {i})" for i in range(n)) + " } { }"


def run(*cmd):
    start = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=SECONDS)
    except subprocess.TimeoutExpired:
        return None, "", SECONDS
    return r.returncode, r.stdout + r.stderr, time.time() - start


for name, src in PROGRAMS.items():
    if sys.argv[1:] and not any(a in name for a in sys.argv[1:]):
        continue
    row = []
    with tempfile.TemporaryDirectory() as d:
        path = f"{d}/a.troth"
        open(path, "w").write(src + "\n")
        for troth in (OLD, TROTH):
            code, text, seconds = run(troth, "tree", path)
            if code:
                row.append(text.split("error[")[-1].split("]")[0] + f" {seconds:.1f} s")
                continue
            size = len(text) // 1000
            code, text, seconds = run(troth, "prove", path)
            verdict = {0: "verified", 1: "refused", 2: "no answer", None: "too slow"}.get(code, str(code))
            row.append(f"{verdict} {seconds:.1f} s, tree {size} kB" + (": " + text[-120:].strip() if code == 2 else ""))
    print(f"{name:36} next: {row[0]:38} now: {row[1]}", flush=True)
