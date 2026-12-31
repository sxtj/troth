#!/usr/bin/env python3
"""Are the reasons in notes true? Looks at what can happen later to each array that a statement reads, by its own analysis of core.

    reasons.py SINKCHECK DIR      after `compare DIR`, which writes DIR/NAME.lowered and DIR/NAME.copies

`read again later`: some way leads to a statement that reads it. `changed or returned later`: some way leads to a `store` or a `ret` of it, and none
to a read. `needed twice here`: neither.
Works in the repository, in the folder research/reviews/copies.
"""
import collections, glob, os, subprocess, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../native"))
from core import parse

sys.setrecursionlimit(100000)
READ, KEPT, TWICE = "it is read again later", "it is changed or returned later", "it is needed twice here"


def reads(e, out):
    if isinstance(e, list):
        if e[0] == "var": out.add(e[1])
        else: [reads(x, out) for x in e]
    return out


def join(a, b): return {x: a.get(x, frozenset()) | b.get(x, frozenset()) for x in a.keys() | b.keys()}
def also(a, xs, what): return join(a, {x: frozenset([what]) for x in xs})


def before(s, after, found, arrays):
    """What can happen to each variable from here on. `found` gets the arrays that a statement gives away, with the reason to copy each."""
    k = s[0]
    if k in ("skip", "prove"): return after
    if k == "seq": return before(s[1], before(s[2], after, found, arrays), found, arrays)
    if k == "ite": return also(join(before(s[3], after, found, arrays), before(s[4], after, found, arrays)), reads(s[2], set()), READ)
    if k == "while":
        head = also(after, reads(s[2], set()), READ)
        while True:
            more = join(head, before(s[-1], head, collections.defaultdict(set), arrays))
            if more == head: break
            head = more
        before(s[-1], head, found, arrays)
        return head
    if k == "assert": return also(after, reads(s[2], set()), READ)
    if k == "store": return also(also(after, [s[2]], KEPT), reads(s[3:], set()) if isinstance(s[3], list) or isinstance(s[4], list) else set(), READ)
    if k == "ret": xs, es, after = [], s[2], {}
    elif k == "call": xs, es = s[2], s[4]
    else: xs, es = [s[2]], [s[3]] if k != "fill" else s[3:5]
    if k == "assign" and s[2] in arrays and not after.get(s[2]): return after
    after = {x: w for x, w in after.items() if x not in xs}
    for e in es:
        if isinstance(e, list) and e[0] == "var" and e[1] in arrays:
            w = after.get(e[1], frozenset())
            found[s[1]].add(READ if READ in w else KEPT if w else TWICE)
    given = {e[1] for e in es if k == "ret" and isinstance(e, list) and e[0] == "var"}
    looked = set().union(*[reads(e, set()) for e in es if not (k == "ret" and isinstance(e, list) and e[0] == "var")])
    return also(also(after, given, KEPT), looked, READ)


if __name__ == "__main__":
    counts, shown = collections.Counter(), collections.Counter()
    for f in sorted(glob.glob(f"{sys.argv[2]}/*.copies")):
        copies = [l.split(" ", 1) for l in open(f).read().splitlines()]
        if not copies: continue
        text = subprocess.run([sys.argv[1], "print"], input=open(f[:-7] + ".lowered").read(), capture_output=True, text=True, check=True).stdout
        found = collections.defaultdict(set)
        for fn in parse(text)[0][1:]:
            before(fn[-1], {}, found, {x for x, t in fn[2][1:] + fn[3][1:] if t[0] == "arr"})
        for label, why in copies:
            ok = why in found[label]
            counts["right" if ok else f"WRONG: says {why}, but {' or '.join(sorted(found[label]))}"] += 1
            if not ok:
                shown[why] += 1
                if shown[why] <= 4: print(f"{f}: label {label}: says {why}, but {found[label]}")
    print(dict(counts))
