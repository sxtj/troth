#!/usr/bin/env python3
"""Programs cut into files, in any order, against the same program in one file, through the command line.

    cut.py TROTH TROTHCK SEED COUNT PROGRAM..      (paths of programs, or folders of them)

Each program is cut between its items by a scanner of its own, so nothing here shares code with troth. The items are dealt to a few files in a
random order. The files get comments, empty lines, tabs, characters outside of ASCII, CRLF, no line break at the end, and there are empty ones.

Then, by the name of each function: the same status, termination, vacuity, and the same obligations, each proved or not. Each position is taken
back to the item and the place in it, and has to be that of the program in one file. The text output has to say the same as the JSON, its line of the source must be the
line of the file, and the marks must be under what the JSON says. Programs with errors: the same.
"""
import json, os, random, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

troth, trothck, seed, count, *paths = sys.argv[1:]
troth = os.path.abspath(troth)
env = dict(os.environ, TROTHCK=os.path.abspath(trothck), TROTH_MEMORY_MB="1500")
programs = []
for p in paths:
    programs += sorted(os.path.join(p, n) for n in os.listdir(p) if n.endswith(".troth")) if os.path.isdir(p) else [p]


def tokens(text):
    """Start, end and text of each token, roughly: words, byte literals and single characters."""
    for m in re.finditer(r"//[^\n]*|b'(?:\\.|[^\\])'|[A-Za-z0-9_]+|\S", text):
        if not m[0].startswith("//"):
            yield m.start(), m.end(), m[0]


def items(text):
    """The items with what comes in front of each one, or None if this doesn't look like a list of items."""
    depth, starts, last = 0, [], ""
    for start, end, t in tokens(text):
        if t in "([{" and len(t) == 1:
            depth += 1
        elif t in ")]}" and len(t) == 1:
            depth -= 1
        elif depth == 0 and t in ("fn", "struct", "enum", "const", "spec") and last != "spec":
            starts.append(start)
        last = t
    if depth or not starts:
        return None
    ends = starts[1:] + [len(text)]
    # Without the comments and spaces at the end, which belong to nothing.
    out = []
    for s, e in zip(starts, ends):
        body = text[s:e]
        stop = max((b for _, b, _ in tokens(body)), default=0)
        out.append(body[:stop])
    return out


def run(cwd, args):
    p = subprocess.run([troth] + args, capture_output=True, env=env, cwd=cwd, stdin=subprocess.DEVNULL)
    return p.returncode, p.stdout.decode(), p.stderr.decode()


class Files:
    """Files with items in them, and the way back from a position to the item."""

    def __init__(self, files):
        self.text, self.where = {}, {}
        for name, parts in files:
            text, where = "", []
            for k, part in parts:
                if k is not None:
                    where.append((len(text), len(text) + len(part), k))
                text += part
            self.text[name], self.where[name] = text, where

    def write(self, cwd, crlf=()):
        for name, text in self.text.items():
            with open(os.path.join(cwd, name), "w", newline="") as f:
                f.write(text.replace("\n", "\r\n") if name in crlf else text)

    def offset(self, name, line, col):
        lines = self.text[name].split("\n")
        assert line <= len(lines) and col <= len(lines[line - 1]) + 1, (name, line, col)
        return sum(len(l) + 1 for l in lines[: line - 1]) + col - 1

    def place(self, name, d):
        a, b = self.offset(name, d["line"], d["col"]), self.offset(name, d["end_line"], d["end_col"])
        found = [(k, a - s, b - s) for s, e, k in self.where[name] if s <= a <= e and b <= e]
        assert found, ("outside of every item", name, d, self.text[name][a:b])
        return found[-1]


def facts(files, answer, only):
    """What a run of `prove --json` or `check --json` says, by function."""
    name = lambda d: d["file"] if only is None else only
    if "functions" not in answer:
        return answer["status"], sorted((d["code"], re.sub(r", at [^ ]*:\d+:\d+$", "", d["message"]), files.place(name(d), d)) for d in answer["diagnostics"])
    return answer["status"], {
        f["name"]: (f["status"], f["termination"], f["vacuous"], sorted((o["kind"], files.place(name(o), o), o["proved"], o.get("goal")) for o in f["obligations"]))
        for f in answer["functions"]
    }


def check_text(files, answer, out, only):
    """The text output names the same places as the JSON, and shows the right line of the right file."""
    want = []
    if "functions" in answer:
        for f in answer["functions"]:
            want += [(o["kind"], o) for o in f["obligations"] if not o["proved"]]
    else:
        want = [(d["code"], d) for d in answer["diagnostics"]]
    lines = out.split("\n")
    seen = []
    for i, l in enumerate(lines):
        m = re.match(r"(\S+?):(\d+):(\d+): error\[([a-z-]+)\]", l)
        if m:
            name, line, col = m[1], int(m[2]), int(m[3])
            source = files.text[name].split("\n")[line - 1]
            assert lines[i + 1] == "    " + source, (l, lines[i + 1], source)
            marks = lines[i + 2][4:]
            pad = marks[: len(marks) - len(marks.lstrip())]
            assert len(pad) == col - 1 and set(marks.strip()) == {"^"}, (l, marks)
            seen.append((m[4], name, line, col, len(marks.strip())))
    expected = []
    for code, d in want:
        name = d["file"] if only is None else only
        width = d["end_col"] - d["col"] if d["end_line"] == d["line"] else len(files.text[name].split("\n")[d["line"] - 1]) - d["col"] + 1
        expected.append((code, name, d["line"], d["col"], max(width, 1)))
    assert seen == expected, (seen, expected)


COMMENTS = ["// a", "/// tab\there", "// é 😀 ﬁ", "//", "// fn no() { }", "", "\t", "  ", "// }", "// b' \""]


def decorate(rng, parts):
    out = [(None, "".join(rng.choice(COMMENTS) + "\n" for _ in range(rng.randrange(3))))]
    for k, item in parts:
        out.append((k, item))
        out.append((None, rng.choice(["\n", "\n\n", " // é\n", "\t\n", "\n" + rng.choice(COMMENTS) + "\n"])))
    if rng.random() < 0.5:
        out[-1] = (None, rng.choice(["", " ", "// end", "\n//", "\t// 😀"]))
    return out


def one(job):
    path, seed = job
    rng = random.Random(seed)
    text = open(path, encoding="utf-8").read()
    if "\r" in text:
        return "carriage return", 0, 0
    parts = items(text)
    if not parts or len(parts) < 2:
        return "one item", 0, 0
    with tempfile.TemporaryDirectory() as cwd:
        numbered = list(enumerate(parts))
        whole = Files([("whole.troth", [p for k, item in numbered for p in ((k, item), (None, "\n"))])])
        whole.write(cwd)
        code, out, err = run(cwd, ["prove", "whole.troth", "--json"])
        if code == 2:
            return "no answer: " + err.strip()[-40:], 0, 0
        first = json.loads(out)
        # An error of the parser hides everything after it, so the order stays.
        in_order = first["status"] == "rejected"
        order = numbered[:]
        n = rng.randrange(2, min(len(parts), 6) + 1)
        if in_order:
            cuts = sorted(rng.sample(range(1, len(parts)), n - 1))
            groups = [order[a:b] for a, b in zip([0] + cuts, cuts + [len(parts)])]
        else:
            rng.shuffle(order)
            groups = [order[i::n] for i in range(n)]
        for _ in range(rng.randrange(3)):
            groups.insert(rng.randrange(len(groups) + 1), [])
        names = rng.sample(["a.troth", "b.troth", "é.troth", "C.TROTH", "d.x.troth", "-e.troth", "x+y.troth", "z.troth"], len(groups))
        files = Files([(name, decorate(rng, g)) for name, g in zip(names, groups)])
        crlf = [name for name in names if rng.random() < 0.3]
        files.write(cwd, crlf)
        code2, out, err = run(cwd, ["prove"] + names + ["--json"])
        assert code2 == code, (path, seed, code, code2, out[:300], err)
        second = json.loads(out)
        assert second["files"] == names, (path, seed)
        a, b = facts(whole, first, "whole.troth"), facts(files, second, None)
        assert a == b, (path, seed, a, b)
        code3, out, err = run(cwd, ["prove"] + names)
        assert code3 == code, (path, seed)
        check_text(files, second, out + err, None)
        if "functions" in second:
            assert [l[5:] for l in out.split("\n") if l.startswith("file ")] == names, (path, seed, out)
        places = len(second.get("diagnostics", [])) + sum(len(f["obligations"]) for f in second.get("functions", []))
        return second["status"], len(names), places


def main():
    rng = random.Random(int(seed))
    jobs = [(p, rng.randrange(10**9)) for p in programs for _ in range(int(count))]
    total, files, places, bad = {}, 0, 0, 0

    def safe(job):
        try:
            return one(job)
        except Exception as e:
            return "FAILED", 0, f"{job}: {type(e).__name__} {str(e)[:1500]}"

    with ThreadPoolExecutor(6) as pool:
        for status, n, p in pool.map(safe, jobs):
            total[status] = total.get(status, 0) + 1
            if status == "FAILED":
                bad += 1
                if bad <= 5:
                    print(p, "\n")
            else:
                files, places = files + n, places + p
    print(f"{len(jobs)} cuts, {files} files, {places} places compared, {bad} failed")
    print(total)
    sys.exit(bad > 0)


main()
