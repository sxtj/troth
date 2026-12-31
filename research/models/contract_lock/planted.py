#!/usr/bin/env python3
"""Plants one bug at a time in what compares a program with approved contracts, and says which test in `tests/approved.rs` notices it.

    python3 tools/limit.py --seconds 170 5 python3 research/models/contract_lock/planted.py DIR [NAME..]

As ../../reviews/elements/planted.py, whose code it uses. The author of the change wrote it, not a reviewer. A few at a time, please.
Nothing notices `samples` and `vacuous`, which only do more work.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../../reviews/elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
APPROVED, MAIN, PARSER, REPORT, TYPES = (f"crates/troth/src/{f}.rs" for f in ("approved", "main", "parser", "report", "types"))

planted.TESTS = [["approved"], ["corpus", "checker", "hostile"]]
planted.BUGS = {
    # What the proof can't see
    "missing": ("a function that is gone is no error", (APPROVED, '                fail("approved-missing", name, format!("the program has no function `{}`", f.name));\n', "")),
    "partial": ("a function may lose its measure", (APPROVED, "if !partial && !program.is_total(g) {", "if false && !partial && !program.is_total(g) {")),
    "own-measure": ("only a measure of the function itself counts, not one of a loop or a callee", (APPROVED, "!program.is_total(g)", "own.fns.len() > 1 && new.fns[g].decreases.is_none() && !program.is_total(g) && program.tree[g].body.callees().contains(&g)")),
    "types": ("types aren't compared", (APPROVED, "Some((_, now)) if *now == text => {}", "Some(_) if true => {}")),
    "no-type": ("a type that is gone is no error", (APPROVED, '                None => fail("approved-type", name, format!("the program has no type `{}`", name.name)),', "                None => {}")),
    "enums": ("enums aren't compared", (APPROVED, "let names = ast.structs.iter().map(|s| &s.name).chain(ast.enums.iter().map(|e| &e.name));", "let names = ast.structs.iter().map(|s| &s.name);")),
    "fields": ("the types of fields aren't compared", (APPROVED, 'format!("{name}: {}", show(ty))', 'format!("{name}: {}", show(ty).len().min(0))')),
    "field-order": ("the order of fields isn't compared", (APPROVED, 's.name, fields.join(", ")', 's.name, { let mut f = fields.clone(); f.sort(); f.join(", ") }')),
    "variant-order": ("the order of variants isn't compared", (APPROVED, 'e.name, variants.join(", ")', 'e.name, { let mut v = variants.clone(); v.sort(); v.join(", ") }')),
    "partial-number": ("the measure of the function with the number from the approved file counts", (APPROVED, "!program.is_total(g)", "!program.is_total(callees.len() - 1)")),
    "field-names": ("the names of fields aren't compared", (APPROVED, 'map(|(name, ty)| format!("{name}: {}", show(ty)))', 'map(|(_, ty)| show(ty))')),
    "payloads": ("the fields of variants aren't compared", (APPROVED, "if tys.is_empty() { name.clone() }", "if tys.len() < 9 { name.clone() }")),
    "itself": ("the approved file is compared with itself", (APPROVED, "let found = definitions(new);", "let found = definitions(own);")),
    "by-number": ("types are found by their number", (APPROVED, "match found.iter().find(|(n, _)| *n == name.name) {", "match found.get(definitions(own).iter().position(|(n, _)| *n == name.name).unwrap()) {")),
    "signature": ("signatures aren't compared", (APPROVED, "if want != now {", "if want.is_empty() && want != now {")),
    "order": ("the order of values and references isn't compared", (APPROVED, "f.order.iter().map(param)", "(0..f.params).collect::<Vec<_>>().iter().map(param)")),
    "reference": ("whether a parameter is `&mut` isn't compared", (APPROVED, 'if x < f.vals { "" } else { "&mut " }', 'if x < f.vals { "" } else { "" }')),
    "result": ("the type of the result isn't compared", (APPROVED, 'format!("fn({}) -> {}", params.join(", "), show(&f.ret))', 'format!("fn({})", params.join(", "))')),
    "integers": ("all integers look the same", (TYPES, 'map_or("int", |(n, _)| n).into()', 'map_or("int", |_| "u64").into()')),
    # The added functions
    "callee": ("the function with the number from the approved file is called", (APPROVED, "body.renumber(&|_| g);", "body.renumber(&|x| x);")),
    "requires": ("the contract is the one of the program: `requires`", (APPROVED, "dec, body, ..f.clone() }", "dec, body, req: program.tree[g].req.clone(), ..f.clone() }")),
    "ensures": ("the contract is the one of the program: `ensures`", (APPROVED, "dec, body, ..f.clone() }", "dec, body, ens: program.tree[g].ens.clone(), ..f.clone() }")),
    "returns": ("the added function doesn't have to return", (APPROVED, "(!ast.partial).then_some(", "(false && !ast.partial).then_some(")),
    "always-returns": ("the added function always has to return", (APPROVED, "(!ast.partial).then_some(", "(true || !ast.partial).then_some(")),
    "name": ("the added function has the name of the function", (APPROVED, """name: format!("{}'", f.name), """, "")),
    "unlinked": ("`trothck` gets the program without them", (APPROVED, "program.tree.iter().cloned().chain(added)", "program.tree.iter().cloned().chain(added.take(0))")),
    "first-only": ("only the first function is compared", (APPROVED, "program.tree.iter().cloned().chain(added)", "program.tree.iter().cloned().chain(added.take(1))")),
    # The file
    "empty": ("a file without functions is fine", (APPROVED, "if ast.fns.is_empty() {", "if false {")),
    "bodies": ("a normal program can have a function without a body", (PARSER, "if self.approved {", 'if self.approved || self.is(";") {')),
    "keyword": ("a normal program can have `partial` functions", (PARSER, "let partial = approved && ", "let partial = ")),
    "semicolon": ("the `;` can be left out", (PARSER, '            self.expect(";")?;\n            (None, itself', '            self.eat(";");\n            (None, itself')),
    # Messages, the command line and the evidence
    "origin": ("errors point into the program", (REPORT, "(Some(a), Some(i)) => (a.file, a.src, &a.compiled, i),", "(Some(a), Some(i)) => (self.file, self.src, &a.compiled, i),")),
    "lengths": ("claims about lengths count as clauses", (APPROVED, "repeat_n(e.span, n - count[1])", "repeat_n(e.span, *n)")),
    "clause": ("a failed `ensures` points to all clauses", (APPROVED, "s.len() == claims.len()", "s.len() > claims.len()")),
    "accepted": ("exit code 0 if the functions of the program are proved", (MAIN, "    if proof.report.accepted { Ok(()) }", "    if proof.report.status[..compiled.tree.len()].iter().all(|s| *s == verify::Status::Proved) { Ok(()) }")),
    "json": ("JSON doesn't name the approved file", (MAIN, 'json("rejected", Some(file), contracts, &diags)', 'json("rejected", None, contracts, &diags)')),
    "ignored": ("other commands ignore it or take it for something else", (MAIN, 'if args.contains(&"--approved") && args[0] != "prove" {', "if false {")),
    "values": ("an option can be the value of the one before", (MAIN, '.filter(|v| !v.starts_with("--"))', "")),
    "twice": ("the last one of two approved files counts", (MAIN, "            if twice {", "            if twice && as_json_only() {"), (MAIN, "/// Of `troth prove`.\n", "fn as_json_only() -> bool {\n    false\n}\n\n/// Of `troth prove`.\n")),
    "late": ("a mistyped name costs the evidence", (MAIN, "    let contracts = approved.map(read).transpose()?;\n", ""), (MAIN, "    let (src, compiled) = load(file)?;\n    let approved = approved.zip", "    let (src, compiled) = load(file)?;\n    let contracts = approved.map(read).transpose()?;\n    let approved = approved.zip")),
    "stays": ("evidence of before stays if the approved file is refused", (MAIN, "    if let Some(dir) = evidence {\n        if dir", "    if let Some(dir) = evidence.filter(|_| approved.is_none()) {\n        if dir")),
    "tree": ("the evidence has the program without the added functions", (REPORT, "source::program(self.tree())", "source::program(&self.compiled.tree)")),
    "hash": ("the manifest has the hash of the program", (REPORT, '                quote(&sha256::hex(a.src.as_bytes())),\n                array(functions),\n                strings(&a.others(&self.compiled.program)),\n                strings(', '                quote(&sha256::hex(self.src.as_bytes())),\n                array(functions),\n                strings(&a.others(&self.compiled.program)),\n                strings(')),
    "others": ("nobody hears of new functions", (APPROVED, ".filter(|name| !named(name))", ".filter(|name| !named(name) && name.is_empty())")),
    "samples": ("the added functions run on samples too", (MAIN, "sample(&compiled.tree, ", "sample(approved.as_ref().map_or(&compiled.tree, |a| &a.tree), ")),
    "vacuous": ("the added functions are searched for contradictions too", (MAIN, "verify::vacuous(&compiled.tree, ", "verify::vacuous(approved.as_ref().map_or(&compiled.tree, |a| &a.tree), ")),
    # `troth contracts`
    "indirectly": ("what a `spec fn` uses is left out", (APPROVED, "        wanted.extend(words_in(&items[i].1));\n", '        if items[i].1[0] == Tok::Sym("fn") {\n            wanted.extend(words_in(&items[i].1));\n        }\n')),
    "says-partial": ("nothing says that a function may not return", (APPROVED, 'out += &format!("partial {text};\\n");', 'out += &format!("{text};\\n");')),
    "too-much": ("functions are printed that nobody asked for", (APPROVED, '(items[i].1[0] != Tok::Sym("fn") || names.contains(&name))', "true")),
}

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
