"""Makes the programs of this review and proves them, one after the other. From the root of the repository, with TROTHCK set if `troth` doesn't find it:

    python3 tools/limit.py --seconds 900 4 python3 research/reviews/text/wrong.py TROTH [NAME..]

Writes to target/work.
"""
import pathlib, subprocess, sys

HERE, WORK = pathlib.Path("research/reviews/text"), pathlib.Path("target/work")
ENGINE = pathlib.Path("examples/loops/matching.troth").read_text()
SUMS = pathlib.Path("research/models/sums")
SAYS, ONE = (SUMS / "what_a_line_says.troth").read_text(), (SUMS / "one_text.troth").read_text()


def change(text, *changes):
    for old, new in changes:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    return text


# Finding 1. After a price above 10^15, count the digits. When there are so many that no `at` exists, the line is an order for 5 each.
huge = change(
    ENGINE,
    ("const WRONG: u8 = 1;\n", "const WRONG: u8 = 1;\nconst HUGE: u8 = 2;\n"),
    ("else if x == b' ' && (l.spaces == 0", "else if x == b' ' && l.kind != HUGE && (l.spaces == 0"),
    ("    else if !is_digit(x) || l.spaces == 0 || (if l.spaces == 1 { l.a } else { l.b }) * 10 + (x - b'0') > LARGEST { wrong(l) }\n",
     """    else if l.kind == HUGE {
        if !is_digit(x) { wrong(l) }
        else if l.b < 3 { Line { kind: HUGE, spaces: l.spaces, a: l.a, b: l.b + 1, ends: false } }
        else { Line { kind: b'B', spaces: 1, a: 5, b: 0, ends: false } }
    }
    else if !is_digit(x) || l.spaces == 0 { wrong(l) }
    else if (if l.spaces == 1 { l.a } else { l.b }) * 10 + (x - b'0') > LARGEST {
        Line { kind: if l.kind == b'B' && l.spaces == 1 { HUGE } else { WRONG }, spaces: l.spaces, a: l.a, b: l.b, ends: l.ends }
    }
"""),
    ("    if x == b' ' && (l.spaces == 0",
     """    if l.kind == HUGE {
        if x < b'0' || x > b'9' { l.kind = WRONG; return l; }
        if l.b < 3 { l.b = l.b + 1; return l; }
        return Line { kind: b'B', spaces: 1, a: 5, b: 0, ends: false };
    }
    if x == b' ' && (l.spaces == 0"""),
    ("    if n > LARGEST { l.kind = WRONG; return l; }",
     "    if n > LARGEST { l.kind = if l.kind == b'B' && l.spaces == 1 { HUGE } else { WRONG }; return l; }"),
)
# Only the invariant of `read_all` changes. Every `requires`, `ensures` and `spec fn` of the proof stays.
says_huge = change(
    SAYS.replace("l.kind != 0 && l.kind != WRONG", "l.kind != 0 && l.kind != WRONG && l.kind != HUGE"),
    ("            l.spaces == 0 ==> l.a == 0",
     """            l.kind == HUGE ==> l.b <= 3 && l.spaces == 1 && o.at[to] > LARGEST && to > 1 && o.bytes[0] == b'B' && o.bytes[1] == b' ' && (forall k in 2..to: is_digit(o.bytes[k])),
            l.kind == HUGE && l.b >= 1 ==> o.at[to] > 10 * LARGEST, l.kind == HUGE && l.b >= 2 ==> o.at[to] > 100 * LARGEST,
            l.kind == HUGE && l.b == 3 ==> o.at[to] > 1000 * LARGEST,
            l.spaces == 0 ==> l.a == 0"""),
    ("l.spaces < 2 ==> l.b == 0,", "l.spaces < 2 && l.kind != HUGE && l.kind != WRONG ==> l.b == 0,"),
)

# What would close it: values that stop at LARGEST + 1, so that every line has them.
CAPPED = """/// `at[k]` is the number that the digits right before byte `k` say, or `LARGEST + 1` if that is less.
spec fn is_text(o: Out) -> bool {
    o.len <= o.bytes.len() && o.at.len() == o.bytes.len() + 1 && o.at[0] == 0
        && (forall k in 0..o.len: o.at[k + 1] == capped(if is_digit(o.bytes[k]) { o.at[k] * 10 + (o.bytes[k] - 48) } else { 0 }))
}
spec fn capped(n: i64) -> i64 { if n > LARGEST { LARGEST + 1 } else { n } }

/// Every line has these values.
fn text(line: [u8]) -> Out
    requires { line.len() <= LONGEST }
    ensures { is_text(result), result.bytes == line, result.len == line.len() }
{
    let mut at: [i64] = [0; line.len() + 1];
    let mut n: i64 = 0;
    let mut i: u64 = 0;
    while i < line.len()
        invariant {
            i <= line.len(), at.len() == line.len() + 1, at[0] == 0, n == at[i], 0 <= n, n <= LARGEST + 1,
            forall k in 0..i: at[k + 1] == capped(if is_digit(line[k]) { at[k] * 10 + (line[k] - 48) } else { 0 }),
        }
        decreases line.len() - i
    {
        if b'0' <= line[i] && line[i] <= b'9' { n = n * 10 + (line[i] - b'0') as i64; } else { n = 0; }
        if n > LARGEST { n = LARGEST + 1; }
        i = i + 1;
        at[i] = n;
    }
    Out { bytes: line, at: at, len: line.len() }
}

"""
def capped(proof): return CAPPED + proof.replace("is_out(o)", "is_text(o)")

QUIET = ("            if s.line.kind != 0 {", "            if s.line.kind != 0 && s.line.kind != WRONG {")
END = "    (s, resized(o, o.len))"
BYTE = "s.line = read(s.line, input[i]);"
LOOP = "    let mut i: u64 = 0;\n    while i < input.len()\n"
RETURNS = [
    ("kind: if l.ends { WRONG } else { l.kind }", "kind: if l.ends && l.kind != 0 { WRONG } else { l.kind }"),
    ("    if l.ends { l.kind = WRONG; }\n    if x == b'\\r' { l.ends = true; return l; }",
     "    if x == b'\\r' { if l.ends && l.kind != 0 { l.kind = WRONG; } l.ends = true; return l; }\n    if l.ends { l.kind = WRONG; }"),
]
two_returns = change(ENGINE, *RETURNS) + change(SAYS, ("l.kind == 0 ==> to == 0 && l.spaces == 0,", "l.kind == 0 ==> l.spaces == 0 && (to == 0 || l.ends),"))
# What would notice it: a line that `step` answers with nothing is empty.
CANCEL = "        result.0.kind == b'C' && result.0.a > 0 ==> ends(o, result.2) && is_cancel(o, result.2, result.0.a),\n"
SILENT = (CANCEL, CANCEL + "        result.0.kind == 0 ==> result.2 == 0 && ends(o, 0),\n")
# Finding 4. The contract of `write` leaves out the line `E`, and the program writes `X 0`.
weak = change(
    ENGINE,
    ("            Done::Nothing => is_error(final(o), old(o).len, final(o).len),\n", "            Done::Nothing => true,\n"),
    ("        Done::Nothing => { put_error(&mut o); }\n", "        Done::Nothing => { put_line(&mut o, b'X', 0); }\n"),
)
TWICE = (HERE / "one_write.troth").read_text()
# name: (program, lines to show what it does)
PROGRAMS = {
    "long-number": (huge + says_huge, b"B 99999999999999999999 5\nS 5 2\n"),
    "capped": (ENGINE + capped(SAYS), b"B 99999999999999999999 5\nS 5 2\n"),
    "capped-long-number": (huge + capped(says_huge), None),
    "step-writes-nothing": (change(ENGINE, (END, "    o.len = 0;\n" + END)) + SAYS, b"B 100 5\nx\nS 99 2\n"),
    "step-hides-errors": (change(ENGINE, QUIET) + SAYS, b"B 100 5\nx\nS 99 2\n"),
    "step-small-letters": (change(ENGINE, (BYTE, "s.line = read(s.line, if input[i] == b'b' { b'B' } else { input[i] });")) + SAYS, b"b 100 5\nx\nS 99 2\n"),
    "step-forgets-the-line": (change(ENGINE, (LOOP, "    s.line = no_line();\n" + LOOP)) + SAYS, None),
    "two-returns": (two_returns, b"\r\r\nB 100 5\n"),
    "silent": (ENGINE + change(SAYS, SILENT), None),
    "silent-two-returns": (change(two_returns, SILENT), None),
    "weak-write": (weak + ONE, b"x\n"),
    "weak-write-twice": (weak + ONE + TWICE, None),
    "one-write": (ENGINE + ONE + TWICE, None),
    "orders": (ENGINE + SAYS + (HERE / "orders.troth").read_text(), None),
}

if __name__ == "__main__":
    troth = sys.argv[1]
    WORK.mkdir(parents=True, exist_ok=True)
    for name in sys.argv[2:] or PROGRAMS:
        text, lines = PROGRAMS[name]
        path = WORK / f"{name}.troth"
        path.write_text(text)
        out = subprocess.run([troth, "prove", path], capture_output=True, text=True).stdout.splitlines()
        print(f"{name:22}", out[-1].split(": ", 1)[-1], *[l.strip() for l in out if "to prove:" in l][:1])
        if lines:
            got = subprocess.run([troth, "serve", path], input=lines, capture_output=True).stdout
            print(" " * 22, lines, "->", got, flush=True)
