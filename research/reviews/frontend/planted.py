"""Plants a bug in the lexer or the parser in Troth, and says who notices: the comparison with the front end in Rust, or the proof.

From the root: python3 tools/limit.py --seconds 1800 4 python3 research/reviews/frontend/planted.py [FIRST [LAST]]
"""
import os, pathlib, shutil, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parents[3]
# Program, what is planted, the text and what replaces it.
PLANTS = [
    ("parser", "operators group to the right", "binary(kind, &mut p, depth, bare, bind + 1)", "binary(kind, &mut p, depth, bare, bind)"),
    ("parser", "`+` binds as tightly as `*`", "if k == b'+' || k == b'-' { return 4; }", "if k == b'+' || k == b'-' { return 5; }"),
    ("parser", "a chained comparison is accepted", "if bind == 3 && next == 3 {", "if false {"),
    ("parser", "`==>` groups to the left", "let right = expr(kind, &mut p, depth, bare);\n    if p.error != 0 { return 0; }\n    add(kind, &mut p, AN_IMPLICATION",
     "let right = binary(kind, &mut p, depth, bare, 1);\n    if p.error != 0 { return 0; }\n    add(kind, &mut p, AN_IMPLICATION"),
    ("parser", "`{` after a name in a condition starts a struct", "if k == b'{' && !bare {", "if k == b'{' {"),
    ("parser", "one level less is allowed", "const HIGHEST: u64 = 200;", "const HIGHEST: u64 = 199;"),
    ("parser", "a level isn't counted on the way back", "    grow(kind, &mut p);\n    if p.error == 0 && p.height < siblings", "    if p.error == 0 && p.height < siblings"),
    ("parser", "the higher sibling is forgotten", "if p.error == 0 && p.height < siblings { p.height = siblings; }", ""),
    ("parser", "`-true` is a constant", "if !number && (minus || k != TRUE && k != FALSE)", "if !number && k != TRUE && k != FALSE"),
    ("parser", "`(T,)` is a type", "if n == 1 && kind[p.pos - 2] == b',' {", "if false {"),
    ("parser", "`(a,)` is a tuple", "if n < 2 { fail(kind, &mut p, SYNTAX, from); return 0; }\n    add(kind, &mut p, A_TUPLE", "add(kind, &mut p, A_TUPLE"),
    ("parser", "`mut x: &mut T` is accepted", "if changes { fail(kind, &mut p, MUT_POSITION, named); return 0; }", ""),
    ("parser", "a method's error is at the dot", "fail(kind, &mut p, UNKNOWN_METHOD, named)", "fail(kind, &mut p, UNKNOWN_METHOD, named - 1)"),
    ("parser", "`permutation` takes any number", "if n != 2 {", "if n == 0 {"),
    ("parser", "an `if` before `}` is a statement", "if kind[p.pos] == b'}' { return (value, true); }\n        let op = if eat", "let op = if eat"),
    ("parser", "an arm with a block needs a comma", "if !eat(kind, &mut p, b',') && !is_block {", "if !eat(kind, &mut p, b',') {"),
    ("parser", "`decreases` of a loop is forgotten", "let head = add(kind, &mut p, CLAUSES, invariants, 0, less, start);", "let head = add(kind, &mut p, CLAUSES, invariants, 0, 0, start);"),
    ("parser", "the parts of a sum are exchanged", "left = add(kind, &mut p, 30 - bind, left, right, 0, from);", "left = add(kind, &mut p, 30 - bind, right, left, 0, from);"),
    ("parser", "check: `if` without looking at `else`", "    if kind[m] != ELSE { return false; }\n", ""),
    ("parser", "check: the last item may end anywhere", "p.op[x] == what && p.from[x] == f && (p.to[x] == t || p.to[x] < t && p.to[x] + 1 == t && kind[p.to[x]] == b',')\n}",
     "p.op[x] == what && p.from[x] == f\n}"),
    ("parser", "check: nodes from the second on", "        if !fits(kind, p, k) { return false; }\n", "        if k > 1 {\n            if !fits(kind, p, k) { return false; }\n        }\n"),
    ("parser", "check: children where there are none", "    if p.c[k] != 0 && !has_c || p.b[k] != 0 && !has_b || p.a[k] != 0 && (op <= A_FINAL || op == A_TYPE || op == A_BINDING) { return false; }\n", ""),
    ("parser", "check: the last token can be anything", " || kind[t] != END { return false; }\n", " { return false; }\n"),
    ("parser", "check: an arm never needs a comma", "return body < k && p.op[body] == A_BLOCK;", "return body < k;"),
    ("parser", "check: `if c { 1 } else { 2 } - 1` is one expression", "return kind[m] == b';' && t == m + 1 && (branches || !starts);", "return kind[m] == b';' && t == m + 1;"),
    ("lexer", "a number without digits is accepted", "    if !any { return (0, BAD_NUMBER); }\n", ""),
    ("lexer", "the largest number is too large", "digits == largest.len() && above", "digits == largest.len()"),
    ("lexer", "`final` is a name", "return FINAL;", "return NAME;"),
]


def main():
    first, last = [int(a) for a in sys.argv[1:]] + [0, len(PLANTS)][len(sys.argv) - 1:]
    env = {**os.environ, "TROTHCK": str(ROOT / "formal/.lake/build/bin/trothck")}
    for i, (program, what, old, new) in list(enumerate(PLANTS))[first:last]:
        with tempfile.TemporaryDirectory() as dir:
            for name in ["lexer", "parser"]:
                shutil.copy(ROOT / f"frontend/{name}.troth", dir)
            path = pathlib.Path(dir) / f"{program}.troth"
            text = path.read_text()
            assert text.count(old) == 1, (what, text.count(old))
            path.write_text(text.replace(old, new))
            test = ["cargo", "test", "-q", "--release", "-p", "troth", "--test", "frontend"]
            r = subprocess.run(test, cwd=ROOT, env={**env, "FRONTEND": dir, "PROGRAMS": "20"}, capture_output=True, text=True)
            compared = "not the comparison" if r.returncode == 0 else "the comparison"
            if "test result: FAILED" not in r.stdout + r.stderr and r.returncode != 0:
                compared = "the compiler: " + r.stderr[-300:]
            r = subprocess.run([ROOT / "target/release/troth", "prove", path], env=env, capture_output=True, text=True)
            report = r.stdout.strip().split("\n")[-1].replace(dir + "/", "")
            print(f"{i} {program}: {what} | {compared} | {report}", flush=True)


main()
