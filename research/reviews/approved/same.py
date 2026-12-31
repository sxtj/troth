#!/usr/bin/env python3
"""Whether two builds of `troth` do the same without `--approved`: output, exit codes and evidence, byte for byte.

    TROTHCK=PATH python3 same.py OLD_TROTH NEW_TROTH DIR [--slow] [--broken N] FILE..

Runs `check`, `check --json`, `tree`, `core`, `prove`, `prove --json`, `prove --evidence` and `run` on every file, and `mutate` too with `--slow`.
`--broken N` also makes N broken programs of the files, by leaving out, doubling or replacing words, for `check --json` alone.
DIR is for the evidence. Exit code 1 if anything differs. Run it through tools/limit.py.
"""
import argparse, concurrent.futures, os, random, re, shutil, subprocess, sys

a = argparse.ArgumentParser()
a.add_argument("old"), a.add_argument("new"), a.add_argument("dir"), a.add_argument("files", nargs="+")
a.add_argument("--slow", action="store_true"), a.add_argument("--broken", type=int, default=0)
a = a.parse_args()
os.makedirs(a.dir, exist_ok=True)
WORDS = ["partial", ";", "fn", "{", "}", "(", ")", "requires", "ensures", "decreases", "const", "spec", "struct", "enum", ",", "&mut", "x", "0", "->", "partial fn", "result", "old(x)", "-1", "@"]


def run(troth, args):
    p = subprocess.run([troth, *args], capture_output=True, stdin=subprocess.DEVNULL, timeout=300)
    return p.returncode, p.stdout, p.stderr


def compare(job):
    file, i = job
    out = []
    commands = [["check", file], ["check", file, "--json"], ["tree", file], ["core", file], ["prove", file], ["prove", file, "--json"], ["run", file]]
    if a.slow:
        commands.append(["mutate", file])
    for c in commands:
        if (x := run(a.old, c)) != (y := run(a.new, c)):
            out.append(f"{c}: {x[0]} {y[0]} {(x[1] + x[2])[:200]} {(y[1] + y[2])[:200]}")
    got = []
    for troth in (a.old, a.new):
        # The name of the folder isn't in the evidence.
        folder = os.path.join(a.dir, f"evidence{i}")
        shutil.rmtree(folder, ignore_errors=True)
        r = run(troth, ["prove", file, "--json", "--evidence", folder])
        got.append((r, {f: open(os.path.join(folder, f), "rb").read() for f in sorted(os.listdir(folder))} if os.path.isdir(folder) else None))
        shutil.rmtree(folder, ignore_errors=True)
    if got[0] != got[1]:
        out.append(f"evidence of {file}")
    return len(commands) + 1, out, got[1][1] is not None


def broken(job):
    file, i = job
    r = random.Random(i)
    toks = re.findall(r"\s+|\w+|[^\w\s]", open(file).read())
    for _ in range(r.randint(1, 3)):
        k = r.randrange(len(toks))
        x = r.random()
        if x < 0.35:
            toks[k] = " "
        elif x < 0.7:
            toks[k] = f" {r.choice(WORDS)} "
        elif x < 0.85:
            toks[k] = f"{toks[k]} {toks[k]}"
        else:
            j = r.randrange(len(toks))
            toks[k], toks[j] = toks[j], toks[k]
    path = os.path.join(a.dir, f"broken{i}")
    open(path, "w").write("".join(toks))
    x, y = (run(t, ["check", path, "--json"]) for t in (a.old, a.new))
    if x == y:
        os.remove(path)
    return 1, [] if x == y else [f"{path}: {x} {y}"[:600]], x[0] == 0


with concurrent.futures.ThreadPoolExecutor(6) as pool:
    all_ = list(pool.map(compare, [(f, i) for i, f in enumerate(a.files)]))
    small = [f for f in a.files if os.path.getsize(f) < 20000]
    more = list(pool.map(broken, [(small[i % len(small)], i) for i in range(a.broken)])) if small else []
differ = [d for x in all_ + more for d in x[1]]
print(f"{len(a.files)} files, {sum(x[0] for x in all_)} commands, {sum(x[2] for x in all_)} with evidence; {len(more)} broken files, of which {sum(x[2] for x in more)} still compile; {len(differ)} DIFFERENT")
print("\n".join(differ[:30]))
sys.exit(bool(differ))
