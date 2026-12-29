#!/usr/bin/env python3
"""Plants the bugs in `patches/` one at a time and says which tests notice.

    python3 tools/limit.py --seconds 180 4 python3 research/reviews/enums/planted.py [--out FILE] [NAME..]

Without names, all of them, which takes longer than 180 s. A patch must apply and build. `git apply -R` takes it back, and
`trothck` is built again after a patch to `formal/`. Needs a clean `crates/` and `formal/`. The exit code is 1 if a bug isn't
noticed, or if a test fails without any.
"""
import json, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
TESTS = ["corpus", "differential", "checker", "proofs", "hostile"]


def sh(*command, folder=ROOT):
    return subprocess.run(command, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")


def failing(formal):
    """The tests that fail, or why there are none."""
    if formal and (b := sh("lake", "build", folder=f"{ROOT}/formal")).returncode:
        return ["DOESN'T BUILD " + b.stdout[-600:]]
    args = [a for t in TESTS for a in ("--test", t)]
    b = sh("cargo", "test", "-q", "-p", "troth", "--no-run", "--message-format=json", *args)
    if b.returncode:
        return ["DOESN'T BUILD " + sh("cargo", "build", "-q", "-p", "troth").stdout[-900:]]
    found = [json.loads(l) for l in b.stdout.splitlines() if l.startswith("{")]
    exes = [(m["target"]["name"], m["executable"]) for m in found if m.get("executable") and m["profile"]["test"]]
    assert len(exes) == len(TESTS)

    def run(exe):
        p = sh(exe[1], folder=f"{ROOT}/crates/troth")
        names = re.findall(r"^test (\S+) \.\.\. FAILED", p.stdout, re.M)
        return [f"{exe[0]}::{n}" for n in names] or ([f"{exe[0]} stopped"] if p.returncode else [])

    with ThreadPoolExecutor() as pool:
        return sum(pool.map(run, exes), [])


def main(args):
    out = open(args[1], "a") if args[:1] == ["--out"] else None
    names = args[2:] if out else args
    names = names or sorted(f[:-6] for f in os.listdir(f"{HERE}/patches"))
    if sh("git", "diff", "--quiet", "HEAD", "--", "crates", "formal").returncode:
        sys.exit("commit the changes to crates/ and formal/ first")
    bad = False
    for name in names:
        patch = f"{HERE}/patches/{name}.patch"
        formal = "b/formal/" in open(patch).read()
        a = sh("git", "apply", patch)
        assert a.returncode == 0, a.stdout
        try:
            tests = failing(formal)
        finally:
            assert sh("git", "apply", "-R", patch).returncode == 0
            if formal:
                assert sh("lake", "build", folder=f"{ROOT}/formal").returncode == 0
        bad |= not tests or tests[0].startswith("DOESN'T")
        line = f"{name:14} {', '.join(tests) or 'NOT NOTICED'}"
        print(line, flush=True)
        if out:
            print(line, file=out, flush=True)
    clean = failing(False)
    print("without a bug:", ", ".join(clean) or "all pass")
    return bad or bool(clean)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
