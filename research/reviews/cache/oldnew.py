#!/usr/bin/env python3
"""Runs the same commands with two versions of troth, without TROTH_CACHE, and compares output, exit code and evidence.

    oldnew.py OLD NEW DIRECTORY SECONDS KIND FILE..     KIND is prove, serve, build, mutate or simple. Run it under limit.py
"""
import filecmp, os, re, shutil, subprocess, sys, time
from collections import Counter

old, new, d, seconds, kind, *files = sys.argv[1:]
end = time.time() + float(seconds)
env = {k: v for k, v in os.environ.items() if k != "TROTH_CACHE"}
os.makedirs(d, exist_ok=True)
codes, different, done, slow = Counter(), 0, 0, 0


def run(troth, args, stdin=b""):
    # Some wrong programs take very long, or never end.
    try:
        r = subprocess.run([troth, *args], env=env, capture_output=True, input=stdin, timeout=6)
    except subprocess.TimeoutExpired:
        return "timeout", b"", b""
    return r.returncode, r.stdout, r.stderr


def compare(args, stdin=b""):
    global different
    a = run(old, args, stdin)
    b = run(new, args, stdin) if a[0] != "timeout" else a
    codes[args[0], b[0]] += 1
    if a != b:
        different += 1
        print("DIFFERENT", args, a[0], b[0], flush=True)
        for x, y in zip(a[1:], b[1:]):
            if x != y:
                print("  old:", x[-300:], "\n  new:", y[-300:])


def wrong(src):
    """The program with a comparison or a number changed."""
    for a, b in [(" <= ", " < "), (" < ", " <= "), (" + 1", " + 2"), (" == ", " != ")]:
        at = [m.start() for m in re.finditer(re.escape(a), src)]
        if at:
            i = at[len(at) // 2]
            yield src[:i] + b + src[i + len(a):]


p = os.path.join(d, "p.troth")
for f in files:
    if time.time() > end:
        break
    done += 1
    src = open(f).read()
    versions = [src, *wrong(src)] if kind in ("prove", "serve", "build") else [src]
    for text in versions:
        if time.time() > end:
            break
        open(p, "w").write(text)
        if kind == "prove":
            compare(["prove", p])
            compare(["prove", p, "--json"])
            if codes["prove", "timeout"] != slow:
                slow = codes["prove", "timeout"]
                continue
            dirs = [os.path.join(d, x) for x in ("ev_old", "ev_new")]
            [shutil.rmtree(x, ignore_errors=True) for x in dirs]
            for t, x in zip((old, new), dirs):
                run(t, ["prove", p, "--evidence", x])
            names = [sorted(os.listdir(x)) if os.path.isdir(x) else None for x in dirs]
            if names[0] != names[1] or names[0] and any(not filecmp.cmp(*(os.path.join(x, n) for x in dirs), shallow=False) for n in names[0]):
                different += 1
                print("DIFFERENT evidence", f, names)
            codes["evidence", bool(names[1])] += 1
            functions = re.findall(r"^fn (\w+)", src, re.M)
            if functions:
                approved = run(old, ["contracts", os.path.abspath(f), *functions])
                if approved[0] == 0:
                    q = os.path.join(d, "approved.troth")
                    open(q, "wb").write(approved[1])
                    compare(["prove", p, "--approved", q])
        elif kind == "serve":
            for data in (b"", b"hello [1, 2] (x)\n" * 300):
                compare(["serve", p], data)
                compare(["serve", p, "--partial"], data)
        elif kind == "build":
            compare(["build", p, os.path.join(d, "out")])
        elif kind == "mutate":
            compare(["mutate", p])
        else:
            for c in ("check", "tree", "core", "run"):
                compare([c, p])
            compare(["check", p, "--json"])
print(f"{kind}: {done} of {len(files)} files, {sum(codes.values())} comparisons, {different} different; command and exit code: {dict(codes)}")
