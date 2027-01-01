#!/usr/bin/env python3
"""Every command, for a program in several files and for the same text in one.

    commands.py TROTH TROTHCK SEED COUNT PROGRAM..      (paths of programs, or folders of them)

The one file is the texts of the others with a line break in between, so both are the same program in the same order, and all output has to be the
same once each `file:line:col` is moved. That includes the evidence, faults, mutants, notes about copies, and the approved file.
"""
import json, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

troth, trothck, seed, count, *paths = sys.argv[1:]
troth = os.path.abspath(troth)
env = dict(os.environ, TROTHCK=os.path.abspath(trothck), TROTH_MEMORY_MB="1500")
programs = []
for p in paths:
    programs += sorted(os.path.join(p, n) for n in os.listdir(p) if n.endswith(".troth")) if os.path.isdir(p) else [p]
NAMES = ["a.troth", "b.troth", "é ü.troth", "C.TROTH", "d.x.troth", "e.troth", "f.troth"]


def cuts(text):
    """Where an item starts at the beginning of a line, and nothing is open."""
    depth, out = 0, []
    for m in re.finditer(r"//[^\n]*|b'(?:\\.|[^\\])'|[A-Za-z0-9_]+|\S", text):
        t = m[0]
        if t in ("(", "[", "{"):
            depth += 1
        elif t in (")", "]", "}"):
            depth -= 1
        elif depth == 0 and t in ("fn", "struct", "enum", "const", "spec") and text[m.start() - 1 : m.start()] == "\n":
            out.append(m.start())
    return out if depth == 0 else []


def one(job):
    path, s = job
    rng = random.Random(s)
    text = open(path, encoding="utf-8").read()
    at = cuts(text)
    if len(at) < 2:
        return "one item", [], 0
    chosen = sorted(rng.sample(at, rng.randrange(1, min(len(at), 5) + 1)))
    # The line break in front of each cut comes from the joint.
    parts = [text[a:b] for a, b in zip([0] + chosen, [c - 1 for c in chosen] + [len(text)])]
    parts = [p for p in parts]
    names = rng.sample(NAMES, len(parts))
    whole = "\n".join(parts)
    assert whole == text
    first = {}
    line = 0
    for n, p in zip(names, parts):
        first[n] = line
        line += p.count("\n") + 1
    bad, moved = [], 0
    with tempfile.TemporaryDirectory() as cwd:
        for n, p in list(zip(names, parts)) + [("whole.troth", whole)]:
            open(os.path.join(cwd, n), "w", newline="").write(p)

        def run(args):
            p = subprocess.run([troth] + args, capture_output=True, env=env, cwd=cwd, input=b"some input\n")
            return p.returncode, p.stdout.decode(), p.stderr.decode()

        any_name = "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))

        def move(out):
            nonlocal moved

            def text_place(m):
                nonlocal moved
                moved += 1
                return f"whole.troth:{int(m[2]) + first[m[1]]}:"

            def json_place(m):
                nonlocal moved
                moved += 1
                return f'"line":{int(m[2]) + first[m[1]]},"col":{m[3]},"end_line":{int(m[4]) + first[m[1]]},'

            out = re.sub(rf'"file":"({any_name})","line":(\d+),"col":(\d+),"end_line":(\d+),', json_place, out)
            out = re.sub(rf"({any_name}):(\d+):", text_place, out)
            out = re.sub(r'"files":\[[^\]]*\]', '"file":"whole.troth"', out)
            # `check` doesn't repeat the name of one file.
            out = re.sub(r'^(\{"status":"\w+",)"file":"whole.troth",', r"\1", out)
            out = out.replace(" + ".join(names), "whole.troth").replace(f"{len(names)} files: ", "whole.troth: ")
            return "".join(l for l in out.splitlines(True) if l[:-1] not in ["file " + n for n in names])

        functions = re.findall(r"^fn (\w+)", text, re.M)
        value = lambda: rng.choice(["0", "1", "7", "255", "-1", "true", "false", "[]", "[1,2,3]", "[true]", "[3,1]"])
        some = rng.sample(functions, min(3, len(functions)))
        commands = [["check"], ["check", "+", "--json"], ["tree"], ["core"], ["prove"], ["prove", "+", "--json"], ["contracts", "+"] + some, ["mutate"], ["serve", "+", "--partial"], ["serve"], ["build", "+", "out"], ["build", "+", "out", "--no-copies"]]
        commands += [["run", "+", rng.choice(functions)] + [value() for _ in range(rng.randrange(4))] for _ in range(12)]
        code, approved, _ = run(["contracts", "whole.troth"] + some)
        if code == 0:
            # Often says more than the program does.
            approved = approved.replace("<=", "<", 1) if rng.random() < 0.6 else approved
            open(os.path.join(cwd, "approved"), "w").write(approved)
            commands += [["prove", "+", "--approved", "approved"], ["prove", "+", "--json", "--approved", "approved"]]
        results = []
        for c in commands:
            given = lambda files: [c[0]] + files + [a for a in c[1:] if a != "+"]
            a, b = run(given(["whole.troth"])), run(given(names))
            b = (b[0], move(b[1]), move(b[2]))
            # With one file, the obligations of the approved file don't say which file they are in.
            b = (b[0], b[1].replace('"file":"approved","line"', '"line"'), b[2])
            results.append((c[0], a[0]))
            if a != b:
                bad.append((path, s, names, c, a, b))
        a, b = run(["prove", "whole.troth", "--evidence", "one"]), run(["prove"] + names + ["--evidence", "many"])
        for n in ["program.tree", "program.certs"]:
            texts = [open(os.path.join(cwd, d, n)).read() if a[0] == 0 else None for d in ("one", "many")]
            if texts[0] != texts[1] or a[0] != b[0]:
                bad.append((path, s, names, "evidence", n))
        if a[0] == 0:
            import hashlib

            manifest = json.load(open(os.path.join(cwd, "many", "manifest.json")))
            if manifest["sources"] != [{"file": n, "sha256": hashlib.sha256(p.encode()).hexdigest()} for n, p in zip(names, parts)]:
                bad.append((path, s, names, "manifest", manifest["sources"]))
            results.append(("evidence", 0))
    return results, bad, moved


def main():
    rng = random.Random(int(seed))
    jobs = [(p, rng.randrange(10**9)) for p in programs for _ in range(int(count))]
    codes, bad, moved, skipped = {}, [], 0, 0
    with ThreadPoolExecutor(6) as pool:
        for results, b, m in pool.map(one, jobs):
            if isinstance(results, str):
                skipped += 1
                continue
            for r in results:
                codes[r] = codes.get(r, 0) + 1
            bad += b
            moved += m
    for b in bad[:4]:
        print("DIFFERENT", *(str(x)[:1200] for x in b), sep="\n  ")
    print(f"{len(jobs) - skipped} programs, {skipped} with one item, {sum(codes.values())} pairs of runs, {moved} places moved, {len(bad)} different")
    print(sorted(codes.items()))
    sys.exit(bool(bad))


main()
