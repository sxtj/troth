#!/usr/bin/env python3
"""A damaged file among other files, against the same file alone, through the command line.

    neighbours.py TROTH TROTHCK SEED COUNT PROGRAM..      (paths of programs, or folders of them)

The others are right and share no name with it, so they must not change its errors: the same codes, messages, places, line of the source and marks, in
text and in JSON. If it has no error alone, it has none here, whatever its last line is.
"""
import json, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

troth, trothck, seed, count, *paths = sys.argv[1:]
troth = os.path.abspath(troth)
env = dict(os.environ, TROTHCK=os.path.abspath(trothck), TROTH_MEMORY_MB="1500")
programs = []
for p in paths:
    programs += sorted(os.path.join(p, n) for n in os.listdir(p) if n.endswith(".troth")) if os.path.isdir(p) else [p]
ODD = ["\r", "\r\n", "\t", "é", "😀", "\u202e", "\ufeff", "\x00", "// ", "'", "b'", "}", "{", "fn ", "1", "\n", ";", "u8", "\x1b", "\u2028"]
OTHERS = ["", "\n", "// é", "\t", "fn qq1() { }", "const QQ2: u8 = b'}'; // {", "\r\n\r\nstruct Qq3 { }\r\n", "// }\nenum Qq4 { Qq5 }", "spec fn qq6() -> bool { true }//"]
NAMES = ["a.troth", "b.troth", "é.troth", "d.troth", "e.troth", "f.troth"]


def damage(rng, text):
    a = rng.randrange(len(text) + 1)
    kind = rng.randrange(6)
    if kind == 0:
        return text[:a]
    if kind == 1:
        # The end is right behind a word, or behind a comment without the end of its line.
        return text[: rng.choice([m.end() for m in re.finditer(r"\w+|//[^\n]*", text)])]
    if kind == 2:
        return text[:a] + rng.choice(ODD) + text[a:]
    if kind == 3:
        return text[:a].replace("\n", "\r\n")
    if kind == 4:
        return text.replace("    ", "\t").rstrip() + rng.choice(["", "\r\n", "\n\n", "\r", " }", "// é", "b'", "/"])
    return text[:a] + text[min(a + rng.randrange(30), len(text)) :]


def one(job):
    path, s = job
    rng = random.Random(s)
    text = damage(rng, open(path, encoding="utf-8").read())
    others = rng.sample(OTHERS, rng.randrange(1, 5))
    files = others + [None]
    rng.shuffle(files)
    names = rng.sample(NAMES, len(files))
    with tempfile.TemporaryDirectory() as cwd:
        for n, t in list(zip(names, files)):
            open(os.path.join(cwd, n), "w", newline="").write(text if t is None else t)
        this = names[files.index(None)]

        def run(args):
            p = subprocess.run([troth] + args, capture_output=True, env=env, cwd=cwd, stdin=subprocess.DEVNULL)
            return p.returncode, p.stdout.decode(), p.stderr.decode()

        # With several files, this message also says where the other one is. It is left out here.
        plain = lambda out: re.sub(r"(is already defined), at [^ \n]+:\d+:\d+", r"\1", out)
        a, b = run(["check", this]), run(["check"] + names)
        b = (b[0], b[1], plain(b[2]))
        if a[0] == 0:
            ok = b == (0, " + ".join(names) + ": ok\n", "")
        else:
            ok = a == b
        x, y = run(["check", this, "--json"]), run(["check", "--json"] + names)
        x, y = json.loads(x[1]), json.loads(plain(y[1]))
        ok &= y.pop("files") == names
        for d in y["diagnostics"]:
            ok &= d.pop("file") == this
        ok &= x == y
        codes = [d["code"] for d in x["diagnostics"]] or ["none"]
        at_end = any(d["line"] == text.count("\n") + 1 for d in x["diagnostics"])
        return ok, codes[0], at_end, (path, s, names, a, b)


def main():
    rng = random.Random(int(seed))
    jobs = [(rng.choice(programs), rng.randrange(10**9)) for _ in range(int(count))]
    codes, bad, ends = {}, 0, 0
    with ThreadPoolExecutor(6) as pool:
        for ok, code, at_end, what in pool.map(one, jobs):
            codes[code] = codes.get(code, 0) + 1
            ends += at_end
            if not ok:
                bad += 1
                if bad <= 4:
                    print("DIFFERENT", *(str(w)[:700] for w in what), sep="\n  ")
    print(f"{len(jobs)} damaged files, {ends} with an error on the last line, {bad} different")
    print(sorted(codes.items(), key=lambda c: -c[1]))
    sys.exit(bad > 0)


main()
