#!/usr/bin/env python3
"""Prints a small program with 2^N obligations: a `spec fn` with one `if`, applied to itself N times.

    nested.py N > nested.troth      N = 10 was stopped above 4 GB before obligations were read one at a time, and takes 2.1 GB now
"""
import sys

term = "n"
for _ in range(int(sys.argv[1])): term = f"w(c, {term})"
print("spec fn w(c: bool, n: i64) -> i64 { if c { n } else { n + 1 } }")
print(f"fn f(c: bool, n: i64) -> bool\n    ensures {{ n <= {term} }}\n{{ c }}")
