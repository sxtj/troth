#!/usr/bin/env python3
"""Plants one mistake at a time in what reads a program from several files, and says which test notices it.

    python3 tools/limit.py --seconds 500 5 python3 research/models/modules/planted.py DIR [NAME..]

As ../../reviews/elements/planted.py, whose code it uses. The author of the change wrote it, not a reviewer.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../../reviews/elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
DIAG, LIB, MAIN, PARSER, REPORT = (f"crates/troth/src/{f}.rs" for f in ("diag", "lib", "main", "parser", "report"))
AT = "        let (file, src, span) = self.at(span);\n"

planted.TESTS = [["files"], ["approved", "native", "serve"]]
planted.BUGS = {
    # What is read
    "last-left-out": ("the last file is left out", (MAIN, "    let all: Result<_, ExitCode> = files.iter()", "    let all: Result<_, ExitCode> = files[..files.len().max(2) - 1].iter()")),
    "not-parsed": ("a file is listed and not parsed", (PARSER, "    for (_, part) in &sources.files {", "    for (_, part) in sources.files.iter().take(2) {")),
    "first-text": ("each file has the text of the first one", (MAIN, "Ok((f.to_string(), read(f)?))", "Ok((f.to_string(), read(files[0])?))")),
    "items": ("the constants of later files are lost", (PARSER, "        all.consts.extend(consts);\n", "        if all.fns.is_empty() {\n            all.consts.extend(consts);\n        }\n")),
    "contracts": ("`troth contracts` prints only the first file", (MAIN, "approved::contracts(&sources.text, ", "approved::contracts(&sources.text[sources.files[0].1.clone()], ")),
    # How it is parsed
    "glued": ("the texts are parsed as one", (PARSER, "    for (_, part) in &sources.files {", "    for part in std::iter::once(&(0..sources.text.len())) {")),
    "lexed-on": ("a file is read up to the start of the next one", (PARSER, "lex(&src[part.clone()])", "lex(&src[part.start..(part.end + 1).min(src.len())])")),
    "no-break": ("there is no line break between two files", (DIAG, "                all.text.push('\\n');\n", "")),
    "duplicates": ("a name can be taken twice if the two are in different files", (LIB, "        let file = parser::parse_files(sources).map_err(|d| vec![d])?;\n", "        let mut file = parser::parse_files(sources).map_err(|d| vec![d])?;\n        let mut names = std::collections::HashSet::new();\n        file.specs.retain(|f| names.insert(f.name.name.clone()));\n")),
    # Where something is
    "next-file": ("the end of a file is in the next one", (DIAG, "part.start <= span.start)", "part.start <= span.start + 1)")),
    "first-file": ("everything is in the first file", (DIAG, ".rfind(|(_, part)| part.start <= span.start)", ".find(|(_, part)| part.start <= span.start)")),
    "not-moved": ("errors in tokens have the position in their file", (PARSER, "map_err(|d| Diag { span: moved(d.span), ..d })", "map_err(|d| Diag { ..d })")),
    "end-not-moved": ("the end of a span is one byte off after the first file", (PARSER, "end: part.start + s.end }", "end: (part.start + s.end + part.start.min(1)).min(src.len()) }")),
    "line-of-all": ("lines are counted over all files", (DIAG, "    pub fn position(&self, span: Span) -> String {\n" + AT, "    pub fn position(&self, span: Span) -> String {\n        let (file, src) = (self.at(span).0, &self.text[..]);\n")),
    "approved-place": ("errors in the approved file are looked up in the program", (REPORT, "approved.map_or_else(|| self.sources.render(&d), |a| render(a.file, a.src, &d))", "approved.filter(|_| self.sources.files.len() < 2).map_or_else(|| self.sources.render(&d), |a| render(a.file, a.src, &d))")),
    "approved-json": ("JSON names no file for errors in the approved one", (REPORT, "json_place(Some(a.file).filter(|_| several), a.src, span)", "json_place(Some(a.file).filter(|_| several && false), a.src, span)")),
    "other": ("the message about a name that is taken points to itself", (LIB, "n.name == this.name && n.span != d.span", "n.name == this.name && n.span == d.span")),
    "other-kind": ("a parameter's name is taken for that of an item", (LIB, "        && let Some(this) = names.iter().find(|n| n.span == d.span)\n        && let Some(other) = names.iter().find(|n| n.name == this.name && n.span != d.span)", "        && let Some(other) =\n            names.iter().find(|n| n.name == sources.text[d.span.start..d.span.end] && n.span != d.span)")),
    # What the answers say
    "list": ("the text lists only the first file", (REPORT, "files.iter().for_each(|(file, _)| out", "files.iter().take(1).for_each(|(file, _)| out")),
    "json-list": ("JSON of a proof lists only the first file", (REPORT, "array(files.iter().map(|(file, _)| quote(file)))", "array(files.iter().take(1).map(|(file, _)| quote(file)))")),
    "check-list": ("JSON of `troth check` lists no files", (DIAG, "let files = if names.len() > 1 {", "let files = if names.len() > 99 {")),
    "hash": ("each file has the hash of all of them", (REPORT, "self.sources.text[part.clone()].as_bytes()", "self.sources.text[part.start.min(0)..].as_bytes()")),
    "manifest-list": ("the manifest leaves out empty files", (REPORT, "self.sources.files.iter().map(source)", "self.sources.files.iter().filter(|f| !f.1.is_empty()).map(source)")),
    # The arguments
    "all-files": ("files are also those after another argument", (MAIN, ".take_while(|a| several && is_source(a))", ".filter(|a| several && is_source(a))")),
    "ends-with": ("`.troth` is a file too", (MAIN, '    Path::new(file).extension().is_some_and(|e| e.eq_ignore_ascii_case("troth"))', '    file.to_ascii_lowercase().ends_with(".troth")')),
    "small": ("only small letters count", (MAIN, 'e.eq_ignore_ascii_case("troth")', 'e == "troth"')),
    "first-only": ("the first file has to end in `.troth`", (MAIN, 'is_some_and(|first| !first.starts_with("--"))', 'is_some_and(|first| is_source(first))')),
    "options": ("options can be files", (MAIN, 'is_some_and(|first| !first.starts_with("--"))', 'is_some_and(|first| !first.is_empty())')),
    "in-front": ("`check --json` takes one file", (MAIN, '["check", "--json", _, ..] | ', '["check", "--json", _] | ')),
    "overwrites": ("`troth build` only spares the first file", (MAIN, "files.iter().any(|file| same(file, out))", "same(files[0], out)")),
    "names": ("only the first name is looked at for control characters", (MAIN, "Ok((f.to_string(), read(f)?))", "Ok((f.to_string(), if *f == files[0] { read(f)? } else { std::fs::read_to_string(f).unwrap_or_default() }))")),
    "late": ("the old evidence is gone before all files are read", (MAIN, "    let sources = read_all(files)?;\n    if let Some(dir) = evidence {\n", "    let sources = read_all(files);\n    if let Some(dir) = evidence {\n        let sources = Sources::new(vec![]);\n"), (MAIN, "= compile(sources, as_json)?", "= compile(sources?, as_json)?")),
    # What a reviewer found, or what the tests of before didn't notice
    "twice": ("the files are read again for the proof", (MAIN, "let (sources, compiled) = compile(sources, as_json)?;", "let (sources, compiled) = load(files, as_json)?;")),
    "raw-name": ("the last name of `troth build` is printed as it is", (MAIN, "file_name(last).and_then(", "Ok(()).and_then(")),
    "note": ("the note about a copy has the line in all files together", (MAIN, 'eprintln!("{}: note: {}", sources.position(d.span), d.message)', 'eprintln!("{file}:{}: note: {}", troth::diag::line_col(&sources.text, d.span.start).0, d.message)')),
    "only-last": ("`troth build` only spares the last file", (MAIN, "files.iter().any(|file| same(file, out))", "same(files[files.len() - 1], out)")),
    "once": ("a file that is given twice counts once", (MAIN, "    let all: Result<_, ExitCode> = files.iter()", "    let mut files = files.to_vec();\n    files.dedup();\n    let all: Result<_, ExitCode> = files.iter()")),
    "failed": ("a proof that fails doesn't list the files", (REPORT, 'files.iter().for_each(|(file, _)| out += &format!("file {file}\\n"));', 'if self.report.accepted {\n files.iter().for_each(|(file, _)| out += &format!("file {file}\\n"));\n }')),
    "ends": ("a place in JSON ends where it starts", (DIAG, "json_place(Some(file).filter(|_| self.files.len() > 1), src, span)", "json_place(Some(file).filter(|_| self.files.len() > 1), src, Span { end: span.start, ..span })")),
}

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
