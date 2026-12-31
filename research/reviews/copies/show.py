#!/usr/bin/env python3
"""show.py NATIVE-REVIEW-FOLDER < core: prints the statements of the last function, one on a line, with labels."""
import sys
sys.setrecursionlimit(99999); sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
from core import parse
def show(e): return e if isinstance(e, str) else "(" + " ".join(map(show, e)) + ")"
def p(s, d):
    k = s[0]
    if k == "seq": p(s[1], d); p(s[2], d)
    elif k == "ite": print(" " * d, "if", s[1], show(s[2])); p(s[3], d + 2); print(" " * d, "else"); p(s[4], d + 2)
    elif k == "while": print(" " * d, "while", s[1], show(s[2])); p(s[-1], d + 2)
    elif k != "skip": print(" " * d, show(s))
f = parse(sys.stdin.read())[0][-1]
print("arrays", *[x for x, t in f[2][1:] + f[3][1:] if t[0] == "arr"]); p(f[-1], 0)
