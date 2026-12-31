#!/usr/bin/env python3
"""Right contracts with long chains, and large ones: does each version accept them, and how long does it take?

    OLD=.. FLAT=.. TROTH=.. python3 tools/limit.py --seconds 300 4 python3 -u research/reviews/index_fixes/chains.py [NAME..]

FLAT is Troth with the conditions for `&&` and `||` as before 9a5cdc5: the condition of a part repeats all parts before it.
"""
import os, subprocess, sys, tempfile, time

VERSIONS = [(n, os.environ[n]) for n in ("OLD", "FLAT", "TROTH") if n in os.environ]
SECONDS = 10
os.environ["TROTH_MEMORY_MB"] = "1500"
LONG = "requires { a.len() > 200 } "
P = {}
for n in (5, 10, 20, 40, 60):
    k = range(n)
    j = lambda op, f: f" {op} ".join(f(i) for i in k)
    P[f"or, constants, {n}"] = f"fn f(a: [u8]) {LONG}ensures {{ {j('||', lambda i: f'a[{i}] > 0')} || a[0] == 0 }} {{ }}"
    P[f"or, never true, {n}"] = f"fn f(a: [u8]) {LONG}ensures {{ !({j('||', lambda i: f'a[{i}] > 255')}) }} {{ }}"
    P[f"or, each guarded, {n}"] = f"fn f(a: [u8]) ensures {{ {j('||', lambda i: f'a.len() == {i}')} || a[{n - 1}] >= 0 }} {{ }}"
    P[f"or, forall, {n}"] = f"fn f(a: [u8]) ensures {{ forall k in 0..a.len(): {j('||', lambda i: f'a[k] == {i}')} || a[k] >= {n} }} {{ }}"
    P[f"or, forall, k + i, {n}"] = f"fn f(a: [u8]) ensures {{ forall k in 0..a.len(): {j('||', lambda i: f'k + {i} >= a.len() || a[k + {i}] == 7')} || a[k] >= 0 }} {{ }}"
    P[f"or, requires, {n}"] = f"fn f(a: [u8]) requires {{ a.len() > 200, {j('||', lambda i: f'a[{i}] > 7')} }} {{ }}"
    P[f"and, constants, {n}"] = f"fn f(a: [u8]) {LONG}ensures {{ {j('&&', lambda i: f'a[{i}] >= 0')} }} {{ }}"
    P[f"and, the same index, {n}"] = f"fn f(a: [u8], i: u64) requires {{ i < a.len(), a[i] == 200 }} ensures {{ {j('&&', lambda i: f'a[i] != {i}')} }} {{ }}"
    P[f"and, requires, {n}"] = f"fn f(a: [u8]) requires {{ a.len() > 200 && {j('&&', lambda i: f'a[{i}] > {i}')} }} {{ }}"
    P[f"and, in an implication, {n}"] = f"fn f(a: [u8], i: u64) ensures {{ i + 200 < a.len() && {j('&&', lambda i: f'a[i + {i}] > 7')} ==> a[i] > 7 }} {{ }}"
    P[f"and, invariant, {n}"] = f"fn f(a: [u8]) requires {{ a.len() > 200, forall k in 0..200: a[k] == 0 }} {{ let mut x: u64 = 0; while x < 9 invariant {{ {j('&&', lambda i: f'a[{i}] == 0')} }} {{ x = x + 1; }} }}"
    P[f"or, elements, {n}"] = f"struct P {{ x: u8, y: u8 }}\nfn f(a: [P]) {LONG}ensures {{ {j('||', lambda i: f'a[{i}].x > a[{i}].y')} || a[0].x <= a[0].y }} {{ }}"
    for op, sign in (("||", "or"), ("&&", "and")):
        part = f"spec fn part(a: [u8], i: u64) -> bool {{ {f' {op} '.join(f'a[i + {k}] >= {9 if op == chr(124) * 2 else 0}' for k in range(10))} }}\n"
        whole = f" {op} ".join(f"part(a, {i})" for i in range(n))
        P[f"{sign}, calls, {n}"] = part + f"fn f(a: [u8]) {LONG}ensures {{ {whole}{' || a[0] < 9' if op == '||' else ''} }} {{ }}"
SPECS = lambda n, body, first: f"spec fn s0(a: [u8], i: u64, j: u64) -> u64 {{ {first} }}\n" + "".join(
    f"spec fn s{k}(a: [u8], i: u64, j: u64) -> u64 {{ {body.replace('F', f's{k - 1}')} }}\n" for k in range(1, n))
for n in (6, 8, 9, 10, 11, 12):
    f = f"fn f(a: [u8], i: u64, j: u64) requires {{ i < a.len(), j < a.len() }} ensures {{ s{n - 1}(a, i, j) >= 0 }} {{ }}"
    P[f"nested, the same, {n}"] = SPECS(n, "F(a, i, j) + F(a, i, j)", "a[i]") + f
    P[f"nested, two in turns, {n}"] = SPECS(n, "F(a, i, j) + F(a, j, i)", "a[i] + a[j]") + f
    P[f"nested, turned once, {n}"] = SPECS(n, "F(a, i, j) + F(a, j, i)", "a[i]") + f
E16 = "enum E { A(u64), B }\n" + "spec fn g0(i: u64) -> u64 { i }\n"
for n in (14, 15, 16, 17, 18, 19):
    gs = "".join(f"spec fn g{k}(i: u64) -> u64 {{ g{k - 1}(i) + g{k - 1}(i) }}\n" for k in range(1, n))
    P[f"no index, value of match, {n}"] = E16 + gs + f"fn f(i: u64) ensures {{ match E::A(g{n - 1}(i)) {{ E::A(k) => true, E::B => true }} }} {{ }}"
    P[f"no index, argument, {n}"] = E16 + gs + f"spec fn t(i: u64) -> bool {{ true }}\nfn f(i: u64) ensures {{ t(g{n - 1}(i)) }} {{ }}"
    P[f"no index, clause, {n}"] = E16 + gs + f"fn f(i: u64) ensures {{ g{n - 1}(i) >= 0 }} {{ }}"

for name, src in P.items():
    if sys.argv[1:] and not any(name.startswith(a) for a in sys.argv[1:]):
        continue
    row = []
    with tempfile.TemporaryDirectory() as d:
        open(f"{d}/a.troth", "w").write(src + "\n")
        for version, troth in VERSIONS:
            start = time.time()
            try:
                r = subprocess.run([troth, "prove", f"{d}/a.troth"], capture_output=True, text=True, timeout=SECONDS)
                said = {0: "yes", 1: "NO", 2: "no answer"}.get(r.returncode, str(r.returncode))
                if "error[spec-too-large]" in r.stdout + r.stderr:
                    said = "too large"
            except subprocess.TimeoutExpired:
                said = "too slow"
            row.append(f"{version} {said:9} {time.time() - start:5.1f} s")
    print(f"{name:34} {'   '.join(row)}", flush=True)
