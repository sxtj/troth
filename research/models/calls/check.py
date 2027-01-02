#!/usr/bin/env python3
"""Whether claims about whole runs, expanded by hand, hold for the right programs and not for the wrong ones.

    python3 tools/limit.py --seconds 120 4 python3 research/models/calls/check.py TROTH [NAME..]

"Not proved" alone could mean that the search gave up. So each wrong program is also run on a text for which a claim is false, and `troth run` has to say so.
"""
import pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
troth, *only = sys.argv[1:]
text = lambda path: (ROOT / path).read_text()
wrong = lambda name: text(f"research/reviews/json/claims/{name}.troth")
calls = lambda name: text(f"research/models/calls/{name}.troth")


def change(t, *pairs):
    for old, new in pairs:
        assert t.count(old) == 1, (t.count(old), old)
        t = t.replace(old, new)
    return t


COMMON = text("research/models/json/brackets.troth") + wrong("lines") + calls("generated") + calls("read")
RUN, STEP, START = calls("brackets_run"), wrong("step"), wrong("start")
# The author of a wrong program keeps the claims and writes the rest. `always_refuses` and `forgets` have another state. They keep the text while it is short, and nobody
# could say more about them. They have no answer of their own for a text that is too long, so the claim asks for a refusal.
other = change(RUN, ("s.long == (text.len() >= LIMIT) && (!s.long ==> s.text == text) && out.len() == 0", "text.len() < LIMIT ==> s.text == text && out.len() == 0"),
               ("too_long(result.3)", "refuses(result.3)"))
# It has no `p` either, so there is nothing to prove the claims with.
proofs = re.findall(r"^    (?:if .*)?(?:same_text|accepts_all)\(.*\n", RUN, re.M)
assert len(proofs) == 4
no_p = change(other, ("result.1.p.open", "result.1.open"), ("".join(proofs[:3]), ""), (proofs[3], ""))
junk = change(STEP, ("input.len() > 0 ==> result.1.len() == 0 && result.0.long", "input.len() > 0 ==> result.0.long"),
              ("return (State { text: join(s.text, input), long: false, p: s.p }, [0; 0]);", "return (State { text: join(s.text, input), long: false, p: s.p }, [b' ']);"))
NONE = 2**64 - 1
ONE = ["every_json_", "[49]", f"[{NONE},{NONE}]", "[0,1]"]
# The program, and for a wrong one a claim and arguments for which it is false.
CASES = {
    "right": (COMMON + STEP + START + RUN, None),
    "upper, which writes while it reads": (text("examples/loops/upper.troth") + calls("upper_run") + calls("generated") + calls("read"), None),
    # `1` is JSON, and is refused.
    "always_refuses": (COMMON + wrong("always_refuses") + no_p, ONE),
    # `1]` is none, and is read as `[1]`.
    "wrong_start": (COMMON + STEP + wrong("wrong_start") + RUN, ["only_json_", "[49,93]", "[0,2]"]),
    # With a limit of 4, the pieces `[1`, `,1,1` and `]` give `[1]`.
    "forgets": (COMMON + wrong("forgets") + other, ["only_json_", "[91,49,44,49,44,49,93]", "[0,2,6,7]"]),
    # A space for each piece, and then the right answer.
    "junk before the end": (COMMON + junk + START + RUN, ONE),
}
failed = 0
with tempfile.TemporaryDirectory() as folder:
    for name, (program, run) in CASES.items():
        if only and not any(o in name for o in only):
            continue
        file = pathlib.Path(folder) / "program.troth"
        file.write_text(program)
        p = subprocess.run([troth, "prove", file], capture_output=True, text=True)
        out = (p.stdout + p.stderr).replace(str(file), "")
        print(f"## {name}: exit code {p.returncode}", *dict.fromkeys(l.strip()[:200] for l in out.split("\n") if re.search("error|unproved|counterexample", l)), sep="\n    ")
        # Refused because of an obligation, and not because the program isn't one.
        ok = p.returncode == 0 if run is None else p.returncode == 1 and "obligations" in out
        if run:
            file.write_text(program.replace("1_000_000_000_000", "4") if name == "forgets" else program)
            r = subprocess.run([troth, "run", file, *run], capture_output=True, text=True)
            print("    run:", (r.stdout + r.stderr).strip())
            ok &= "`ensures` doesn't hold for this result" in r.stdout + r.stderr
        print("    as expected" if ok else "    NOT AS EXPECTED")
        failed += not ok
sys.exit(failed > 0)
