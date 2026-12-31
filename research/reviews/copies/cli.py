#!/usr/bin/env python3
"""What `troth build` does with and without `--no-copies`, against the version before.

    TROTHCK=.. cli.py NEW-TROTH OLD-TROTH FILE.troth..

For each file: the same exit code and output as before, apart from notes. With `--no-copies`: the same without notes, and with notes exit code 1,
`array-copied` at the same places in the same order, and an older file stays as it was. Prints the notes with their line.
"""
import os, re, subprocess, sys, tempfile

NEW, OLD = map(os.path.abspath, sys.argv[1:3])
bad = 0


def check(what, ok, more=""):
    global bad
    if not ok:
        bad += 1
        print(f"WRONG {what} {more}")


def run(*command, folder, env=None, text=None):
    r = subprocess.run(command, cwd=folder, capture_output=True, env=env, input=text)
    return r.returncode, r.stdout.decode(), r.stderr.decode()


with tempfile.TemporaryDirectory() as d:
    for path in sys.argv[3:]:
        name, src = os.path.basename(path), open(path).read()
        open(f"{d}/{name}", "w").write(src)
        for f in ("p", "q"):
            if os.path.exists(f"{d}/{f}"): os.remove(f"{d}/{f}")
        old = run(OLD, "build", name, "p", folder=d)
        before = open(f"{d}/p", "rb").read() if os.path.exists(f"{d}/p") else None
        if before is not None: os.remove(f"{d}/p")
        new = run(NEW, "build", name, "p", folder=d)
        lines = new[2].splitlines(True)
        notes = [l for l in lines if ": note: this copies" in l]
        rest = "".join(l for l in lines if l not in notes)
        check(name, (new[0], new[1], rest) == old, f"\n{old}\n{new}")
        check(name, os.path.exists(f"{d}/p") == (before is not None), "makes a program")
        places = [tuple(map(int, l.split(":")[1:3])) for l in notes]
        check(name, places == sorted(set(places)), "order")
        print(f"{name}: exit {new[0]}, {len(notes)} notes")
        for (line, col), l in zip(places, notes):
            print(f"  {line}:{col} {l.split('because ')[1].strip()}\n      {src.splitlines()[line - 1]}\n      {' ' * (col - 1)}^")
        # With the option, in both places that are allowed. There is an older file.
        for args in (["build", name, "q", "--no-copies"], ["build", "--no-copies", name, "q"]):
            open(f"{d}/q", "wb").write(b"older")
            os.utime(f"{d}/q", (1000, 1000))
            strict = run(NEW, *args, folder=d)
            found = [(int(a), int(b), c) for a, b, c in re.findall(r":(\d+):(\d+): error\[array-copied\]: this copies an array, because (.*)", strict[2])]
            if notes:
                check(name, strict[0] == 1 and strict[1] == new[1].replace(new[1].splitlines(True)[-1], ""), f"strict {strict}")
                check(name, [f[:2] for f in found] == places and [f[2] for f in found] == [l.split("because ")[1].strip() for l in notes], "other places")
                check(name, "note: this copies" not in strict[2] and os.stat(f"{d}/q").st_mtime == 1000 and open(f"{d}/q", "rb").read() == b"older", "the older file")
            else:
                same = strict[0] == new[0] and strict[1].replace("q: built", "p: built") == new[1] and strict[2] == new[2]
                check(name, same, f"strict without notes\n{new}\n{strict}")
                check(name, (open(f"{d}/q", "rb").read() == b"older") == (new[0] != 0), "the program")
            left = sorted(os.listdir(d))
            check(name, all(f in ("p", "q") or f.endswith(".troth") for f in left), str(left))
    # Usage.
    one = os.path.basename(sys.argv[3])
    for args in (["build", one, "--no-copies", "q"], ["build", one, "q", "--no-copies", "--no-copies"], ["build", one, "--no-copies"], ["build", "--no-copies", one],
                 ["build", "--no-copies", "--no-copies", "q"], ["build", one, "q", "--copies"], ["run", one, "--no-copies"], ["check", one, "--no-copies"], ["build", "--no-copies"]):
        a, b = run(NEW, *args, folder=d), run(OLD, *args, folder=d)
        print(" ".join(args), "-> new", a[0], (a[1] + a[2]).splitlines()[:1], "old", b[0], (b[1] + b[2]).splitlines()[:1])
    # No rustc.
    env = {"PATH": "/usr/bin:/bin", "TROTHCK": os.path.abspath(os.environ["TROTHCK"]), "HOME": d}
    a, b = run(NEW, "build", one, "q", folder=d, env=env), run(OLD, "build", one, "q", folder=d, env=env)
    print("without rustc: new", a, "\n               old", b)
print(f"{bad} wrong")
sys.exit(bad > 0)
