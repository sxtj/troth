#!/usr/bin/env python3
"""One file, with an old and a new troth: the same exit code, output and files, byte for byte, for damaged programs too.

    old_new.py OLD NEW TROTHCK SEED COUNT PROGRAM..      (paths of programs, or folders of them)

Takes COUNT programs, damages most of them (cut off, a piece deleted, copied or swapped, CRLF, tabs, other characters, no line break at the end),
and runs every command on them. A usage text counts as the same as another one.
"""
import os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

old, new, trothck, seed, count, *paths = sys.argv[1:]
old, new = os.path.abspath(old), os.path.abspath(new)
env = dict(os.environ, TROTHCK=os.path.abspath(trothck), TROTH_MEMORY_MB="1500")
programs = []
for p in paths:
    programs += sorted(os.path.join(p, n) for n in os.listdir(p) if n.endswith(".troth")) if os.path.isdir(p) else [p]
ODD = ["\r", "\r\n", "\t", "é", "😀", "\u202e", "\ufeff", "\x00", "// ", "'", "b'", "}", "{", "fn ", "1", "\n", ";", "u8", "\x1b"]


def damage(rng, text):
    kind = rng.randrange(8)
    a, b = sorted(rng.randrange(len(text) + 1) for _ in range(2))
    b = min(b, a + 60)
    if kind == 0:
        return text[:a]
    if kind == 1:
        return text[:a] + text[b:]
    if kind == 2:
        return text[:b] + text[a:]
    if kind == 3:
        return text.replace("\n", "\r\n")
    if kind == 4:
        return text.rstrip("\n")
    if kind == 5:
        words = list(re.finditer(r"\w+", text))
        x, y = rng.choice(words), rng.choice(words)
        return text[: x.start()] + y[0] + text[x.end():]
    if kind == 6:
        return text[:a] + rng.choice(ODD) + text[a:]
    return text


def run(exe, args, text):
    with tempfile.TemporaryDirectory() as cwd:
        with open(cwd + "/p.troth", "w", newline="") as f:
            f.write(text)
        p = subprocess.run([exe] + args, capture_output=True, env=env, cwd=cwd, input=b"some input\n")
        err = b"usage" if p.stderr.startswith(b"usage: ") else p.stderr
        found = {}
        for at, _, names in os.walk(cwd):
            for n in names:
                data = open(os.path.join(at, n), "rb").read()
                found[os.path.relpath(os.path.join(at, n), cwd)] = "a program" if data[:4] == b"\xcf\xfa\xed\xfe" else data
        return p.returncode, p.stdout, err, found


def one(job):
    path, seed = job
    rng = random.Random(seed)
    text = damage(rng, open(path, encoding="utf-8").read())
    names = re.findall(r"\bfn (\w+)", text) or ["f"]
    f = rng.choice(names)
    value = lambda: rng.choice(["0", "1", "255", "-1", "true", "[]", "[1,2,3]", "[true]", "x", "5 // c"])
    commands = [
        ["check", "p.troth"], ["check", "--json", "p.troth"], ["check", "p.troth", "--json"], ["tree", "p.troth"], ["core", "p.troth"],
        ["prove", "p.troth", "--evidence", "ev"], ["prove", "p.troth", "--json"], ["contracts", "p.troth", f] + rng.sample(names, min(2, len(names))),
        ["run", "p.troth", f] + [value() for _ in range(rng.randrange(4))], ["run", "p.troth"], ["serve", "p.troth", "--partial"], ["serve", "p.troth"],
        ["prove", "p.troth", "--approved", "p.troth", "--json"],
    ]
    if rng.random() < 0.15:
        commands += [["mutate", "p.troth"], ["build", "p.troth", "out"], ["build", "--no-copies", "p.troth", "out"]]
    out = []
    for c in commands:
        a, b = run(old, c, text), run(new, c, text)
        out.append((c, a[0], None if a == b else (a, b)))
    return path, seed, out


def main():
    rng = random.Random(int(seed))
    jobs = [(rng.choice(programs), rng.randrange(10**9)) for _ in range(int(count))]
    codes, bad = {}, 0
    with ThreadPoolExecutor(6) as pool:
        for path, s, rows in pool.map(one, jobs):
            for c, code, different in rows:
                codes[(c[0], code)] = codes.get((c[0], code), 0) + 1
                if different:
                    bad += 1
                    if bad <= 5:
                        print("DIFFERENT", path, s, c, *(str(x)[:500] for x in different), sep="\n  ")
    print(f"{len(jobs)} programs, {sum(codes.values())} pairs of runs, {bad} different")
    print(sorted(codes.items()))
    sys.exit(bad > 0)


main()
