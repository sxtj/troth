#!/usr/bin/env python3
"""Changes to account.troth, and whether `troth prove` notices them if the old contracts are locked with lock.py. Run from the root of the repository
after `cargo build --release`: python3 tools/limit.py --seconds 60 3 python3 research/models/contract_lock/cases.py"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
TROTH = os.path.join(HERE, "../../../target/release/troth")
APPROVED = os.path.join(HERE, "account.troth")
BASE = open(APPROVED).read()

# Name, what is replaced, and whether the proof alone should accept it.
CASES = [
    ("same", [], True),
    ("stronger requires", [("requires { ok(a) }", "requires { ok(a), n < 50 }")], False),
    ("weaker ensures", [(", !result ==> final(a) == old(a) }", " }")], False),
    ("spec fn changed", [("a.bal <= a.limit && a.limit <= MAX", "a.limit <= MAX"), ("n <= a.limit - a.bal", "a.bal <= a.limit && n <= a.limit - a.bal")], False),
    ("constant changed", [("u64 = 100", "u64 = 50")], False),
    ("narrower type", [("deposit(a: &mut Acc, n: u64)", "deposit(a: &mut Acc, n: u8)"),
                       ("n <= a.limit - a.bal { a.bal = a.bal + n;", "n as u64 <= a.limit - a.bal { a.bal = a.bal + n as u64;")], False),
    ("measure lost", [("  decreases a.len() - i\n", "")], True),
    ("function renamed", [("fn deposit", "fn deposit2")], True),
    ("fields swapped", [("{ bal: u64, limit: u64 }", "{ limit: u64, bal: u64 }")], True),
    ("weaker requires", [("a.len() <= 1000 }", "a.len() <= 2000 }")], True),
    ("stronger ensures", [("!result ==> final(a) == old(a) }", "!result ==> final(a) == old(a) && n > old(a).limit - old(a).bal }")], True),
    ("written differently", [("spec fn ok(a: Acc) -> bool { a.bal <= a.limit && a.limit <= MAX }",
                              "spec fn ok(x: Acc) -> bool { !(x.limit > 100) && !(x.limit < x.bal) }")], True),
]


def prove(path):
    return subprocess.run([TROTH, "prove", path], capture_output=True, text=True)


bad = 0
with tempfile.TemporaryDirectory() as tmp:
    new, locked = os.path.join(tmp, "new.troth"), os.path.join(tmp, "locked.troth")
    for name, changes, accepted in CASES:
        text = BASE
        for a, b in changes:
            assert a in text, a
            text = text.replace(a, b)
        with open(new, "w") as f: f.write(text)
        alone = prove(new).returncode == 0
        said = subprocess.run([sys.executable, os.path.join(HERE, "lock.py"), new, APPROVED, locked], capture_output=True, text=True, check=True).stdout.strip()
        result = prove(locked)
        partial = [l.split()[0] for l in result.stdout.splitlines() if "_approved" in l and " partial " in l]
        fine = alone and (result.returncode == 0) == accepted
        bad += not fine
        print(f"{'ok ' if fine else 'BAD'} {name:20} proof {'passes' if result.returncode == 0 else 'fails ':6} {said} {' '.join(p + ' is partial' for p in partial)}")
sys.exit(bad != 0)
