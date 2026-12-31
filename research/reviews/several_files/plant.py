#!/usr/bin/env python3
"""Plants mistakes in how several files are read, one at a time, and says whether the tests notice.

    plant.py REPOSITORY [NAME..]      in a copy: this changes files under crates/troth/src, and puts them back

TESTS="files hostile" runs these test programs. Without it, only `files`.
"""
import os, subprocess, sys

root, *only = sys.argv[1:]
SRC = os.path.join(root, "crates/troth/src/")
PLANTS = {
    # The first one is blatant, to see that the tests run this copy.
    "control: no file is read": ("main.rs", "files.iter().map(|f| Ok((f.to_string(), read(f)?)))", "files.iter().map(|f| Ok((f.to_string(), String::new())))"),
    "note of build is about the whole text": ("main.rs", 'eprintln!("{}: note: {}", sources.position(d.span), d.message)', 'let (l, c) = troth::diag::line_col(&sources.text, d.span.start); eprintln!("{file}:{l}:{c}: note: {}", d.message)'),
    "approved obligations without a file": ("report.rs", "json_place(Some(a.file).filter(|_| several), a.src, span)", "json_place(Some(a.file).filter(|_| several && false), a.src, span)"),
    "approved obligations name the first file": ("report.rs", "json_place(Some(a.file).filter(|_| several), a.src, span)", "json_place(Some(&self.sources.files[0].0[..]).filter(|_| several), a.src, span)"),
    "manifest hashes the whole text": ("report.rs", "sha256::hex(self.sources.text[part.clone()].as_bytes())", "{ _ = part; sha256::hex(self.sources.text.as_bytes()) }"),
    "JSON ends where it starts": ("diag.rs", "        json_place(Some(file).filter(|_| self.files.len() > 1), src, span)", "        json_place(Some(file).filter(|_| self.files.len() > 1), src, Span { end: span.start, ..span })"),
    "only lower case .troth is a source": ("main.rs", 'is_some_and(|e| e.eq_ignore_ascii_case("troth"))', 'is_some_and(|e| e == "troth")'),
    "files after an option": ("main.rs", 'args.get(1).is_some_and(|first| !first.starts_with("--"))', "true"),
    "only the first file can't be overwritten": ("main.rs", "files.iter().any(|file| same(file, out))", "same(files[0], out)"),
    "only the last file can't be overwritten": ("main.rs", "files.iter().any(|file| same(file, out))", "same(files[files.len() - 1], out)"),
    "a path that is given twice counts once": ("main.rs", "    let all: Result<_, ExitCode> = files.iter()", "    let mut files = files.to_vec(); files.dedup();\n    let all: Result<_, ExitCode> = files.iter()"),
    "an empty file isn't listed": ("diag.rs", "        for (name, text) in files {\n", "        for (name, text) in files {\n            if text.is_empty() && !all.files.is_empty() { continue; }\n"),
    "a carriage return at the end of a file is dropped": ("diag.rs", "            all.text += &text;", "            all.text += text.trim_end_matches('\\r');"),
    "where the other name is, by the last one": ("lib.rs", "let Some(other) = names.iter().find(", "let Some(other) = names.iter().rfind("),
    "a second --json in front": ("main.rs", 'if let ["check", "--json", _, ..] | ["serve", "--partial", _, ..]', 'if let ["check", "--json", _] | ["serve", "--partial", _]'),
    "evidence without reading first": ("main.rs", "        let sources = read_all(files)?;\n        Checker::find()", "        let sources = Sources::new(files.iter().map(|f| (f.to_string(), String::new())).collect());\n        Checker::find()"),
    "a proof that fails names no files": ("report.rs", 'files.iter().for_each(|(file, _)| out += &format!("file {file}\\n"));', 'if self.report.accepted { files.iter().for_each(|(file, _)| out += &format!("file {file}\\n")); }'),
    "step-requires of start in the wrong file": ("main.rs", "eprint!(\"{}\", sources.render(&Diag { code: \"step-requires\", message: message.into(), span }));", "eprint!(\"{}\", render(files[files.len() - 1], &sources.text, &Diag { code: \"step-requires\", message: message.into(), span }));"),
}


def test():
    p = subprocess.run([sys.executable, "tools/limit.py", "--seconds", "300", "4", "cargo", "test", "-q", "-p", "troth", *[a for t in os.environ.get("TESTS", "files").split() for a in ("--test", t)]], cwd=root, capture_output=True, text=True)
    out = p.stdout + p.stderr
    failed = sorted({l.split()[1].strip("'") for l in out.split("\n") if l.startswith("thread '") and "panicked" in l})
    return p.returncode, failed or out[-600:]


missed = []
for name, (file, old, new) in PLANTS.items():
    if only and not any(o in name for o in only):
        continue
    text = open(SRC + file).read()
    assert text.count(old) == 1, (name, text.count(old))
    try:
        open(SRC + file, "w").write(text.replace(old, new))
        code, what = test()
    finally:
        open(SRC + file, "w").write(text)
    print(("noticed    " if code else "NOT NOTICED"), name, "" if not code else what, flush=True)
    if not code:
        missed.append(name)
print(len(missed), "not noticed")
