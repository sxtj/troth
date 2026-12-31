#!/usr/bin/env python3
"""Long and deep functions, to time a build: long.py DIR writes DIR/{straight,late,deep}.troth."""
import sys

d = sys.argv[1]
n = 1500
# Many assignments that wait at once.
late = "".join(f"let b{i} = a; " for i in range(n)) + "let mut s: u64 = 0; " + "".join(f"if b{i}.len() > s {{ s = b{i}.len(); }} " for i in range(0, n, 5))
open(f"{d}/late.troth", "w").write(f"fn main() -> u64 {{ let a = [1; 3]; {late} s }}\n")
straight = "".join(f"let b{i} = a; " for i in range(n)) + "let mut s: u64 = 0; " + "".join(f"s = b{i}.len(); " for i in range(n))
open(f"{d}/straight.troth", "w").write(f"fn main() -> u64 {{ let a = [1; 3]; {straight} s }}\n")
# `changes` and `looks` go through what is inside at each level.
body = "let c = a; s = c.len(); " * 20
deep = ""
for i in range(90): deep = f"let d{i} = a; if s < {i} {{ {body} {deep} }} s = d{i}.len(); "
open(f"{d}/deep.troth", "w").write(f"fn main() -> u64 {{ let a = [1; 3]; let mut s: u64 = 0; {deep} s }}\n")
