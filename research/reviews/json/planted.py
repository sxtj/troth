"""Plants mistakes in copies of examples/json, one at a time, and says whether `troth prove` still accepts the program.

    python3 tools/limit.py --seconds 590 4 python3 research/reviews/json/planted.py TROTH [program|specification|NAME..]

If the mistake is in the body of a function, only that function is proved, because nothing changes for the others. Those that it calls are left with their contracts, and call themselves instead of what they do.
If it is in a definition, all of the program is proved. What is still accepted is built, and its answers to the texts in crates/troth/tests/json.rs are compared with the right ones.
A definition of the output that says less isn't noticed by either. For that, there is research/models/json/one_text.troth.
"""
import ast, pathlib, re, subprocess, sys, tempfile, time

ROOT = pathlib.Path(__file__).resolve().parents[3]
FILES = [ROOT / "examples/json" / f"{f}.troth" for f in ("grammar", "tokens", "parse", "minify", "exact")]
SOURCE = "".join(f.read_text() for f in FILES)
ONE_TEXT = (ROOT / "research/models/json/one_text.troth").read_text()
troth = str(pathlib.Path(sys.argv[1]).resolve())

# name: (function, old, new)
PROGRAM = {
    "space-forgets-return": ("skip_spaces", " || text[i] == b'\\r')", ")"),
    "space-takes-form-feed": ("skip_spaces", " || text[i] == b'\\r')", " || text[i] == b'\\r' || text[i] == 0x0c)"),
    "digits-without-nine": ("skip_digits", "text[i] <= b'9'", "text[i] < b'9'"),
    "leading-zero": ("read_number", "if start < text.len() && text[start] == b'0' { start + 1 } else { skip_digits(text, start) }", "skip_digits(text, start)"),
    "point-without-digits": ("read_number", "        if t.frac == t.to { return t; }\n", ""),
    "exponent-without-digits": ("read_number", "        if end == t.to { return t; }\n", ""),
    "no-large-e": ("read_number", " || text[t.frac] == b'E')", ")"),
    "no-plus": ("read_number", " || text[t.to] == b'+')", ")"),
    "plus-first": ("next_token", "if b == b'-' ||", "if b == b'-' || b == b'+' ||"),
    "words-by-three-letters": ("matching", "while n < word.len()", "while n + 1 < word.len()"),
    "no-false": ("read_word", "else if text[from] == b'f' {", "else if text[from] == b'F' {"),
    "control-characters": ("char_size", "a < 0x20 ||", "a < 0x1f ||"),
    "no-delete": ("char_size", "a < 0x20 ||", "a < 0x20 || a == 0x7f ||"),
    "no-escaped-slash": ("char_size", " || b == b'/'", ""),
    "escaped-quote-of-c": ("char_size", " || b == b'/'", " || b == b'/' || b == b'\\''"),
    "three-hex-digits": ("char_size", "if c && d && e && f { 6 }", "if c && d && e { 6 }"),
    "surrogates": ("char_size", " || a == 0xed && b > 0x9f", ""),
    "overlong-two": ("char_size", "a < 0xc2", "a < 0xc0"),
    "overlong-three": ("char_size", " || a == 0xe0 && b < 0xa0", ""),
    "overlong-four": ("char_size", " || a == 0xf0 && b < 0x90", ""),
    "above-10ffff": ("char_size", " || a == 0xf4 && b > 0x8f", ""),
    "no-four-bytes": ("char_size", "a > 0xf4", "a > 0xef"),
    "forgets-size": ("read_string", "        sizes[t.to] = size;\n", ""),
    "string-without-end": ("read_string", "    t\n}", "    t.kind = STRING;\n    t\n}"),
    "no-colon": ("next_token", " || b == b':'", ""),
    "stops-at-comma": ("all_tokens", "while t[n].kind > BAD_EXP", "while t[n].kind > BAD_EXP && t[n].kind != b','"),
    "comma-at-the-end": ("can_stand", "else if a.kind == b',' { value } else { b.kind == b',' || b.kind == b']' }", "else if a.kind == b',' { value || b.kind == b']' } else { b.kind == b',' || b.kind == b']' }"),
    "comma-in-object": ("can_stand", "else if a.kind == b',' { b.name }", "else if a.kind == b',' { b.name || b.kind == b'}' }"),
    "values-without-comma": ("can_stand", "else { b.kind == b',' || b.kind == b'}' }", "else { b.kind == b',' || b.kind == b'}' || b.name }"),
    "two-values": ("can_stand", "if i == 0 { value } else { b.kind == END }", "if i == 0 { value } else { b.kind == END || value }"),
    "stays-inside": ("open_after", "return t[now.open].open;", "return now.open;"),
    "one-name": ("nest", "(t[n].kind == b'{' || t[n].kind == b',')", "t[n].kind == b'{'"),
    "end-inside-brackets": ("parse", " || j.tokens[n].open != NONE", ""),
    "accepts-nothing-as-text": ("parse", " || n == 0", ""),
    "refuses-all": ("parse", "if !whole ||", "if whole ||"),
    "a-byte-too-many": ("places", "at[n + 1] = at[n] + (t[n].to - t[n].from);", "at[n + 1] = at[n] + (t[n].to - t[n].from) + 1;"),
    "last-token-missing": ("compact", "while n < j.count", "while n + 1 < j.count"),
    "one-byte-missing": ("copy_to", "while n < to - from\n", "while n + 1 < to - from\n"),
    "no-line-feed": ("compact", "[b'\\n'; at[j.count] + 1]", "[b' '; at[j.count] + 1]"),
    "digits-backwards": ("refusal", "back[count - 1 - i]", "back[i]"),
    "six-digits": ("refusal", "count < 20 &&", "count < 6 &&"),
    "another-byte": ("step", "refusal(if last.kind <= BAD_EXP && last.kind != END { last.to } else { last.from })", "refusal(last.from)"),
    "no-byte": ("step", "refusal(if last.kind <= BAD_EXP && last.kind != END { last.to } else { last.from })", "refusal(0)"),
    "step-refuses-all": ("step", "    if !s.parsed.ok {", "    if s.parsed.ok || !s.parsed.ok {"),
    "step-forgets-long": ("step", "s.long = s.long || input", "s.long = input"),
    "step-forgets-a-piece": ("step", "if !s.long { append(&mut s, input); }", "if !s.long && input.len() > 1 { append(&mut s, input); }"),
    "step-answers-early": ("step", "        return (s, [0; 0]);\n", "        return (s, input);\n"),
    "step-reads-the-rest": ("step", "    s.bytes = resized(s.bytes, s.len, s.len);\n", ""),
    "append-in-front": ("append", "copy_to(&mut s.bytes, s.len, input, 0, input.len());", "copy_to(&mut s.bytes, 0, input, 0, input.len());"),
    "append-without-length": ("append", "    s.len = s.len + input.len();\n", ""),
    "start-in-an-array": ("start", "State { bytes: [0; 0], len: 0,", "State { bytes: [b'['; 1], len: 1,"),
}
SPECIFICATION = {
    "spec-no-return": (None, " || b == 0x0d }", " }"),
    "spec-form-feed": (None, " || b == 0x0d }", " || b == 0x0d || b == 0x0c }"),
    "spec-leading-zero": (None, " && (text[from] == b'0' ==> to == from + 1) }", " }"),
    "spec-point-alone": (None, "text[from] == b'.' && digits(text, from + 1, to) }", "text[from] == b'.' && (to == from + 1 || digits(text, from + 1, to)) }"),
    "spec-escaped-u": (None, "b == b'r' || b == b't' }\n/// `UTF8", "b == b'r' || b == b't' || b == b'u' }\n/// `UTF8"),
    "spec-surrogates": (None, " && (a == 0xed ==> b <= 0x9f)", ""),
    "spec-quote-inside": (None, " && text[from] != b'\"' && text[from] != b'\\\\'\n", " && text[from] != b'\\\\'\n"),
    "spec-nul": (None, "to == from + 4 && text[from] == b'n' && text[from + 1] == b'u' && text[from + 2] == b'l' && text[from + 3] == b'l'\n", "to == from + 4 && text[from] == b'n' && text[from + 1] == b'u' && text[from + 2] == b'l'\n"),
    "spec-comma-at-the-end": (None, "else if a.kind == b',' { begins_value(b) } else", "else if a.kind == b',' { begins_value(b) || b.kind == b']' } else"),
    "spec-two-colons": (None, " || t.kind == STRING && !t.name }\n\nspec fn is_word", " || t.kind == STRING }\n\nspec fn is_word"),
    "spec-any-end": (None, "if i == 0 { begins_value(t[i]) } else { t[i].kind == END }", "if i == 0 { begins_value(t[i]) } else { true }"),
    "spec-stays-inside": (None, "t[i].open < i && t[i + 1].open == t[t[i].open].open }\n    else { t[i + 1]", "t[i].open < i && t[i + 1].open == t[i].open }\n    else { t[i + 1]"),
    "spec-anything-between": (None, " && spaces(text, j.tokens[i].to, j.tokens[i + 1].from) && opens(j.tokens, i))", " && opens(j.tokens, i))"),
    "spec-anything-in-front": (None, "        && spaces(text, 0, j.tokens[0].from) && j.tokens[0].open == NONE\n", "        && j.tokens[0].open == NONE\n"),
    "spec-no-end": (None, "        && j.tokens[j.count].kind == END\n", ""),
    "spec-tokens-overlap": (None, "j.tokens[i].to <= j.tokens[i + 1].from && ", ""),
    "spec-output-no-line-feed": (None, " && out[at[j.count]] == b'\\n'\n", "\n"),
    "spec-output-gaps": (None, "at[i + 1] == at[i] + (j.tokens[i].to - j.tokens[i].from))", "at[i + 1] >= at[i] + (j.tokens[i].to - j.tokens[i].from))"),
    "spec-any-refusal": (None, "is_refusal(out: [u8]) -> bool {\n", "is_refusal(out: [u8]) -> bool {\n true || "),
    "spec-any-too-long": (None, "is_too_long(out: [u8]) -> bool {\n", "is_too_long(out: [u8]) -> bool {\n true || "),
}


def plant(function, old, new):
    if not function:
        assert SOURCE.count(old) == 1, old
        return SOURCE.replace(old, new)
    before, name, rest = SOURCE.partition(f"\nfn {function}(")
    body, end, after = rest.partition("\n}\n")
    body += end
    assert body.count(old) == 1, (function, old)
    return before + name + body.replace(old, new) + after


def only(text, function):
    """The program with this function, and those that it calls. These only call themselves, so that nothing about them has to be proved again."""
    functions = list(re.finditer(r"^fn (\w+)(.*)", text, re.M))
    ends = {}
    for m in functions:
        start = re.compile(r"^\{", re.M).search(text, m.start()).start()
        ends[m[1]] = start, text.index("\n}\n", start) + 2 if text.startswith("{\n", start) else text.index("\n", start)
    body = text[slice(*ends[function])]
    for m in reversed(functions):
        start, end = ends[m[1]]
        if m[1] == function:
            continue
        if re.search(rf"\b{m[1]}\(", body):
            args = ", ".join(("&mut " if t.startswith("&mut") else "") + n for n, t in re.findall(r"(\w+): (&mut \S+|\S+)", m[2]))
            text = f"{text[:start]}{{ {m[1]}({args}) }}{text[end:]}"
        else:
            text = text[: m.start()] + text[end:]
    return text


def texts():
    tables = (ROOT / "crates/troth/tests/json.rs").read_text().split("\nfn answer(")[0]
    found = re.findall(r'\(\s*(?:(b"(?:[^"\\]|\\.)*")|br#"(.*?)"#),', tables)
    assert len(found) == sum(int(n) for n in re.findall(r"\); (\d+)\] = \[", tables))
    return [ast.literal_eval(plain) if plain else raw.encode() for plain, raw in found] + [b" " * 1_234_567]


def answers(program):
    return [subprocess.run([program], input=t, capture_output=True).stdout for t in texts()]


with tempfile.TemporaryDirectory() as folder:
    path = pathlib.Path(folder)

    def run(command, text, *more):
        (path / "json.troth").write_text(text)
        return subprocess.run([troth, command, str(path / "json.troth"), *more], capture_output=True, text=True)

    right = None
    plants = PROGRAM | SPECIFICATION
    chosen = sys.argv[2:] or list(plants)
    chosen = [n for c in chosen for n in ({"program": PROGRAM, "specification": SPECIFICATION}.get(c) or [c])]
    seen = {}
    for name in chosen:
        plant(*plants[name])
    for function in sorted({plants[n][0] for n in chosen} - {None}):
        p = run("prove", only(SOURCE, function))
        assert p.returncode == 0, (function, p.stdout, p.stderr)
    for name in chosen:
        function, old, new = plants[name]
        text, start = plant(function, old, new), time.time()
        p = run("prove", only(text, function) if function else text)
        assert p.returncode in (0, 1) and "obligations" in p.stdout, (name, p.stdout[-500:], p.stderr[-500:])
        unproved = re.findall(r"^(\w+) +unproved", p.stdout, re.M)
        seen[name] = "refused" if p.returncode else "ACCEPTED"
        print(f"{name:26} {seen[name]} {' '.join(unproved)}  {time.time() - start:.0f} s", flush=True)
        if p.returncode == 0:
            if right is None:
                assert run("build", SOURCE, str(path / "right")).returncode == 0
                right = answers(path / "right")
            built = run("build", text, str(path / "wrong"))
            differ = [t for t, a, b in zip(texts(), right, answers(path / "wrong")) if a != b] if built.returncode == 0 else built.stderr
            print("    the tests notice it, by", differ[0] if differ else "NOTHING", flush=True)
            if not function:
                print("    one_text.troth is", "accepted too" if run("prove", text + ONE_TEXT).returncode == 0 else "refused", flush=True)
    print(len(seen), "mistakes,", sum(v == "refused" for v in seen.values()), "refused by the proof")
