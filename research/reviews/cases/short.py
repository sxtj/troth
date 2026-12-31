#!/usr/bin/env python3
"""`vcgen --short` against `vcgen`, and the names that `troth` gives against `hashlib`.

    export NEW=. OLD=COPY_OF_THE_PARENT
    short.py FILE..     Troth programs, or trees that end in .tree. Without VERDICTS=1, only the texts are compared.

Expanded as text, `--short` has to be `vcgen` byte for byte. With VERDICTS=1, the names in `troth prove --json` have to be the first 12
digits of SHA-256 of the formulas, one on each line, and old and new `troth prove` have to say the same, apart from obligations that got shorter.
"""
import hashlib, json, os, re, subprocess, sys, tempfile, time
from collections import Counter

NEW, OLD = (os.path.abspath(os.environ.get(n, ".")) for n in ("NEW", "OLD"))
TROTH, CK = "/target/release/troth", "/formal/.lake/build/bin/trothck"
count, bad = Counter(), []


def split(line):
    """The parts of `(ob FN LABEL KIND (HYPS) GOAL (VARS))`, each as text."""
    out, depth, start = [], 0, 1
    for m in re.finditer(r"[() ]", line):
        c, i = m[0], m.start()
        if c == "(": depth += 1
        elif c == ")":
            depth -= 1
            if depth == 0: out.append(line[start:i])
        elif depth == 1:
            out.append(line[start:i])
            start = i + 1
    return out


def inner(text):
    return split("(" + text[1:-1] + ")") if text != "()" else []


def lines(path):
    """The lines of `vcgen`, one at a time, because they can be large."""
    with subprocess.Popen([NEW + CK, "vcgen", path], stdout=subprocess.PIPE, text=True) as p:
        yield from (l.rstrip("\n") for l in p.stdout)


def one(file):
    tmp = tempfile.mkdtemp(prefix="short")
    tree = file
    if not file.endswith(".tree"):
        out = subprocess.run([NEW + TROTH, "tree", file], capture_output=True, text=True)
        if out.returncode:
            count["don't compile"] += 1
            return
        open(tree := tmp + "/tree", "w").write(out.stdout)
    short = subprocess.run([NEW + CK, "vcgen", "--short", tree], capture_output=True, text=True)
    if short.returncode:
        count["ill-typed"] += 1
        return
    known, ids, sizes, texts = [], [], [0, len(short.stdout)], short.stdout.splitlines()
    n = 0
    for full in lines(tree):
        parts = split(texts[n])
        hyps = inner(parts[4])
        same = int(hyps[1])
        if hyps[0] != "same" or same > len(known): return bad.append(f"{file}: line {n}: {texts[n][:200]}")
        known = known[:same] + hyps[2:]
        parts[4] = "(" + " ".join(known) + ")"
        if "(" + " ".join(parts) + ")" != full: return bad.append(f"{file}: line {n} differs")
        ids.append(parts[3] + "-" + hashlib.sha256("".join(p + "\n" for p in known + [parts[5]]).encode()).hexdigest()[:12])
        known.append(parts[5])
        sizes[0] += len(full) + 1
        count["shared formulas"] += same
        n += 1
    if n != len(texts): bad.append(f"{file}: {len(texts)} lines instead of {n}")
    count["files"] += 1; count["obligations"] += n; count["bytes"] += sizes[0]; count["bytes short"] += sizes[1]
    if os.environ.get("VERDICTS") and tree != file:
        both = []
        for d in (NEW, OLD):
            start = time.monotonic()
            out = subprocess.run([d + TROTH, "prove", file, "--json"], capture_output=True, text=True, env={**os.environ, "TROTHCK": d + CK})
            both.append((out.returncode, json.loads(out.stdout), time.monotonic() - start))
        (c, new, s), (d, old, t) = both
        got = [o["id"] for f in new.get("functions", []) for o in f["obligations"]]
        if [i.split("-")[-1] for i in ids] != [i.split("-")[-1] for i in got]: bad.append(f"{file}: other names than hashlib")
        if c != d or [(f["name"], f["status"], f["vacuous"], f["counterexample"]) for f in new["functions"]] != [(f["name"], f["status"], f["vacuous"], f["counterexample"]) for f in old["functions"]]:
            bad.append(f"{file}: verdicts: now {c}, before {d}")
        a, b = ([o for f in v["functions"] for o in f["obligations"]] for v in (new, old))
        count["obligations before"] += len(b); count["proved"] += sum(o["proved"] for o in a); count["proved before"] += sum(o["proved"] for o in b)
        count["verified"] += c == 0
        changed = sum(x["id"] != y["id"] for x, y in zip(a, b)) if len(a) == len(b) else "?"
        if a != b: print(f"{os.path.relpath(file, NEW)}: {len(b)} -> {len(a)} obligations, {changed} with another name, {t:.1f} s -> {s:.1f} s")


if __name__ == "__main__":
    for file in sys.argv[1:]: one(file)
    for b in bad: print("BAD", b)
    print(dict(count), "bad", len(bad))
    sys.exit(bool(bad))
