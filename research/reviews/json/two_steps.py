"""Makes two wrong programs from examples/json that leave alone what somebody has to read: grammar.troth, and exact.troth from "The two claims" on.

    python3 two_steps.py OUT      writes OUT/two_steps and OUT/one_length, each with five files for `troth prove`

two_steps       `step` refuses every text. The right one is still there under another name, for the proofs
one_length      `step` refuses every text of 4321 bytes, and is right otherwise

The second review made both, for the claims as they were at c6d4d69. They called no `start`, took a state that somebody else had made, and relied on what the
contract of `step` says, through `is_parsed`. That can be made to say less, and the difference proved about the other function. Both programs were verified, and
the second one passed all tests. Now `every_json` isn't proved.
"""
import pathlib, sys

FILES = "grammar tokens parse minify exact".split()
source = pathlib.Path(__file__).resolve().parents[3] / "examples/json"
for name in "two_steps", "one_length":
    new = {f: (source / f"{f}.troth").read_text() for f in FILES}

    def change(file, old, by):
        assert new[file].count(old) == 1, (file, old)
        new[file] = new[file].replace(old, by)

    change("parse", "spec fn is_parsed(text: [u8], p: Parsed) -> bool {",
           "spec fn is_parsed(text: [u8], p: Parsed) -> bool { p.ok ==> is_json(text, p.json) }\nspec fn is_right(text: [u8], p: Parsed) -> bool {")
    change("parse", "ensures { is_parsed(text, result) }", "ensures { is_right(text, result) }")
    change("exact", "is_json(text, theirs), is_parsed(text, p) }", "is_json(text, theirs), is_right(text, p) }")
    whole = new["minify"]
    right = whole[whole.index("fn step("):whole.index("/// Puts `input` behind")]
    parse = "    s.parsed = parse(s.bytes);\n"
    if name == "two_steps":
        wrong = right[:right.index(parse)] + "    s.parsed.ok = false;\n    (s, refusal(0))\n}\n\n"
    else:
        wrong = right.replace(parse, parse + "    if s.len == 4321 { s.parsed.ok = false; return (s, refusal(0)); }\n")
    answer = "is_answer(result.0, old(s), result.1)"
    right_too = right.replace("fn step(", "fn right_step(").replace(answer, answer + " && is_right(result.0.bytes, result.0.parsed)")
    assert wrong != right and right_too.count("is_right") == 1
    change("minify", right, wrong + right_too)
    folder = pathlib.Path(sys.argv[1]) / name
    folder.mkdir(parents=True)
    for f in FILES:
        (folder / f"{f}.troth").write_text(new[f])
