#!/usr/bin/env python3
"""Right programs whose obligations have goals of the same shape.

    wide.py sum N      adds N numbers in straight lines. Claim I needs all facts about the I numbers before it
    wide.py reads N    the same with the elements of an array
    wide.py chain N    x0 <= x1, .., and then x0 <= xI for every I, each in a branch of its own
    wide.py many N     N functions with the same goal, each with another constant in what it needs
"""
import sys

kind, n = sys.argv[1], int(sys.argv[2])
if kind == "sum":
    print(f"fn sum({', '.join(f'x{i}: u8' for i in range(n))}) -> u64 {{\n    let mut s: u16 = 0;")
    for i in range(n):
        print(f"    s = s + (x{i} as u16);")
    print("    s as u64\n}")
elif kind == "reads":
    print(f"fn sum(a: [u8]) -> u32 requires {{ a.len() == {n} }} {{\n    let mut s: u32 = 0;")
    for i in range(n):
        print(f"    s = s + (a[{i}] as u32);\n    assert s <= {255 * (i + 1)};")
    print("    s\n}")
elif kind == "chain":
    print(f"fn chain(c: u64, {', '.join(f'x{i}: i64' for i in range(n + 1))}) -> bool {{")
    print("\n".join(f"    if x{i} > x{i + 1} {{ return false; }}" for i in reversed(range(n))))
    print("\n".join(f"    if c == {i} {{ assert x0 <= x{i}; return true; }}" for i in range(1, n + 1)))
    print("    false\n}")
elif kind == "many":
    for i in range(n):
        print(f"fn f{i}(x: i64, y: i64) -> i64 {{ if {i} <= x {{ if x <= y {{ assert 0 <= y; }} }} y }}")
