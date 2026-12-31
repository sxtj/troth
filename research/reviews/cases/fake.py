#!/usr/bin/env python3
"""What `troth prove` makes of a `trothck` whose `vcgen` prints something else. Only `check` is real.

    export NEW=. OLD=COPY_OF_THE_PARENT
    python3 tools/limit.py --seconds 100 4 python3 research/reviews/cases/fake.py

Exit code 1 and "verified" only with a `check` that says so. Anything above 2 is a crash. For the parent, the same change of its longer lines.
"""
import os, re, subprocess, sys, tempfile
from short import split

NEW, OLD = (os.path.abspath(os.environ.get(n, ".")) for n in ("NEW", "OLD"))
TROTH, CK = "/target/release/troth", "/formal/.lake/build/bin/trothck"
PROGRAM = """fn inc(x: i32) -> i32 requires { x < 10, x > 0 } ensures { result == x + 1, result < 12 } { x + 1 }
fn two(a: [u8]) -> u8 requires { a.len() > 2 } ensures { result == a[1] } { a[1] }
"""
WRONG = PROGRAM + "fn bad(x: u8) -> u8 ensures { result > x } { x }\n"
dir = tempfile.mkdtemp(prefix="fake")
nots = lambda n, p: "(not " * n + p + ")" * n


def on(n, change):
    """Changes line n."""
    return lambda ls: [change(l) if i == n % len(ls) else l for i, l in enumerate(ls)]


hyps = lambda new: lambda l: re.sub(r"\(same \d+", new, l)
CASES = {
    "as it is": lambda ls: ls, "nothing": lambda ls: [], "empty lines between": lambda ls: [x for l in ls for x in (l, "")],
    "same 2^64-1": on(1, hyps(f"(same {2**64 - 1}")), "same 2^64": on(1, hyps(f"(same {2**64}")), "same -1": on(1, hyps("(same -1")), "same 1 too many": on(1, lambda l: re.sub(r"\(same (\d+)", lambda m: f"(same {int(m[1]) + 1}", l)),
    "same 1 too few": on(1, lambda l: re.sub(r"\(same (\d+)", lambda m: f"(same {int(m[1]) - 1}", l)), "same 0 everywhere": lambda ls: [hyps("(same 0")(l) for l in ls],
    "same x": on(1, hyps("(same x")), "same (0)": on(1, hyps("(same (0)")), "same alone": on(1, lambda l: re.sub(r"\(same \d+[^)]*\)", "(same)", l, count=1)), "same missing": on(1, hyps("(")), "(same) 0": on(1, hyps("((same) 0")),
    "same twice": on(1, lambda l: re.sub(r"\(same (\d+)", r"(same \1 same \1", l)), "same +1": on(1, lambda l: re.sub(r"\(same ", "(same +", l)),
    "()": on(1, lambda l: "()"), "atom": on(1, lambda l: "ob"), "(ob)": on(1, lambda l: "(ob)"), "hypotheses are an atom": on(1, lambda l: "(ob 0 0 overflow same true ())"), "two on a line": lambda ls: [ls[0] + ls[1]] + ls[2:],
    "cut off in the last line": lambda ls: ls[:-1] + [ls[-1][:len(ls[-1]) // 2]], "without the last line": lambda ls: ls[:-1], "one more line": lambda ls: ls + [ls[-1]], "last line first": lambda ls: ls[-1:] + ls[:-1],
    "not UTF-8": on(1, lambda l: l + "\udcff"), "NUL": on(1, lambda l: l + "\0"), "tabs": lambda ls: [l.replace(" ", "\t") for l in ls],
    "all goals are true": lambda ls: ["(" + " ".join(split(l)[:5] + ["true", "()"]) + ")" for l in ls], "goal is a type": on(1, lambda l: "(ob 0 0 overflow (same 0) (int 0 1) ())"),
    "function 99": on(1, lambda l: re.sub(r"^\(ob \d+", "(ob 99", l)), "function 1 for 0": on(1, lambda l: re.sub(r"^\(ob \d+", "(ob 1", l)), "label 99": on(1, lambda l: re.sub(r"^\(ob (\d+) \d+", r"(ob \1 99", l)), "function -1": on(1, lambda l: re.sub(r"^\(ob \d+", "(ob -1", l)),
    "variables of variables": on(-1, lambda l: re.sub(r" \([^()]*(\([^()]*\) ?)*\)\)$", " ((0 4000000000)))", l)),
    "10,000 nots": on(1, lambda l: f"(ob 0 0 overflow (same 0) {nots(10**4, 'true')} ())"), "1,000,000 nots": on(1, lambda l: f"(ob 0 0 overflow (same 0) {nots(10**6, 'true')} ())"),
    "1,000,000 (": on(1, lambda l: "(" * 10**6), "large numbers": on(1, lambda l: f"(ob 0 0 overflow (same 0 (lt (var 1) {10**60})) true ())"),
}


def prove(troth, lines, change, program):
    src, fake = dir + "/p.troth", dir + "/trothck"
    open(src, "w").write(program)
    # The second call is for the warning about `requires`, with another program.
    lines = change(lines)
    if troth == OLD: lines = [l.replace("(same 0", "(").replace("( ", "(") for l in lines]
    open(dir + "/out", "w", errors="surrogateescape").write("".join(l + "\n" for l in lines))
    open(fake, "w").write(f'#!/bin/sh\nif [ "$1" = vcgen ]; then cat {dir}/out; exit 0; fi\nexec {troth}{CK} "$@"\n')
    os.chmod(fake, 0o755)
    out = subprocess.run([troth + TROTH, "prove", src], capture_output=True, text=True, errors="replace", env={**os.environ, "TROTHCK": fake})
    text = [l for l in (out.stderr + out.stdout).splitlines() if "panicked" in l] or (out.stdout + out.stderr).splitlines()
    text = re.sub(r"\S*/(p\.troth|checker\.rs|verify\.rs|report\.rs)", r"\1", text[-1] if "panicked" not in text[0] else text[0])
    return out.returncode, "verified" in out.stdout and "NOT verified" not in out.stdout, text[:90]


bad = 0
for program in (PROGRAM, WRONG):
    print("\n" + ("All of it holds:" if program is PROGRAM else "One function is wrong:"))
    texts = {}
    for troth, args in ((NEW, ["vcgen", "--short"]), (OLD, ["vcgen"])):
        tree = dir + "/tree"
        open(dir + "/p.troth", "w").write(program)
        open(tree, "w").write(subprocess.run([troth + TROTH, "tree", dir + "/p.troth"], capture_output=True, text=True).stdout)
        texts[troth] = subprocess.run([troth + CK, *args, tree], capture_output=True, text=True).stdout.splitlines()
    for name, change in CASES.items():
        now, before = (prove(t, texts[t], change, program) for t in (NEW, OLD))
        crash = now[0] not in (0, 1, 2)
        bad += crash or program is WRONG and now[1]
        print(f"{name:26} now {now[0]} {'verified' if now[1] else ''} {now[2]}" + (f"\n{'':26} before {before[0]} {before[2]}" if crash or "same" not in name and before[0] != now[0] else ""))
print("crashes, or a wrong function that is verified:", bad)
