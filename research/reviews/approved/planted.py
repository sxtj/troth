#!/usr/bin/env python3
"""Plants one mistake at a time in what compares a program with approved contracts, and says which test notices it.

    python3 tools/limit.py --seconds 400 6 python3 research/reviews/approved/planted.py DIR [NAME..]

A reviewer chose these, not the author of the change. They are others than in ../../models/contract_lock/planted.py, whose way of planting it
shares through ../elements/planted.py. It has to be three folders below the root, and DIR has to exist. Three names at a time take about five minutes the first time.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
APPROVED, MAIN, PARSER, REPORT = (f"crates/troth/src/{f}.rs" for f in ("approved", "main", "parser", "report"))

planted.TESTS = [["approved"], ["proofs", "hostile", "corpus"]]
planted.BUGS = {
    # Which proof counts
    "only-added": ("exit code 0 if only the added functions are proved, whatever the program's own proofs say",
        (MAIN, "    if proof.report.accepted { Ok(()) }", "    let last = proof.approved.as_ref().map_or(0, |_| compiled.tree.len());\n    if proof.report.status[last..].iter().all(|s| *s == verify::Status::Proved) { Ok(()) }")),
    "json-status": ("in JSON, an approved function has the status of the program's function with its number",
        (REPORT, "                    quote(&f.name),\n                    quote(status_name(self.report.status[i])),", "                    quote(&f.name),\n                    quote(status_name(self.report.status[i - self.compiled.tree.len()])),")),
    "text-status": ("in the text too, with its termination and its obligations",
        (REPORT, "out += &(self.line(self.compiled.tree.len() + i, &f.name, width)", "out += &(self.line(i, &f.name, width)")),
    # What is compared
    "nested-tuples": ("`((A, B), C)` is the same as `(A, (B, C))` in a signature",
        (APPROVED, "    let show = |ty| types::show(&p.structs, &p.enums, ty);\n    let param", "    let show = |ty| types::show(&p.structs, &p.enums, ty).replace(['(', ')'], \"\");\n    let param")),
    "new-result": ("a result where none was approved is no error",
        (APPROVED, "            if want != now {", "            if want != now && !(want.ends_with(\"-> ()\") && now.starts_with(want.trim_end_matches(\"()\"))) {")),
    "long-types": ("only the first 60 characters of a type are compared",
        (APPROVED, "Some((_, now)) if *now == text => {}", "Some((_, now)) if now.chars().take(60).eq(text.chars().take(60)) => {}")),
    # The added functions
    "swapped-refs": ("two `&mut` parameters of one type change places in the call",
        (PARSER, "    let call = expr(E::Call(name.clone(), params.iter().map(arg).collect()));",
         "    let mut args: Vec<Expr> = params.iter().map(arg).collect();\n    let same = |i: usize| params[i].by_ref && params[i + 1].by_ref && format!(\"{:?}\", params[i].ty.kind).split(\"span\").next() == format!(\"{:?}\", params[i + 1].ty.kind).split(\"span\").next();\n    if let Some(i) = (1..params.len()).map(|i| i - 1).find(|i| same(*i)) {\n        args.swap(i, i + 1);\n    }\n    let call = expr(E::Call(name.clone(), args));")),
    "swapped-values": ("two parameters by value of one type change places in the call",
        (PARSER, "    let call = expr(E::Call(name.clone(), params.iter().map(arg).collect()));",
         "    let mut args: Vec<Expr> = params.iter().map(arg).collect();\n    let same = |i: usize| !params[i].by_ref && !params[i + 1].by_ref && format!(\"{:?}\", params[i].ty.kind).split(\"span\").next() == format!(\"{:?}\", params[i + 1].ty.kind).split(\"span\").next();\n    if let Some(i) = (1..params.len()).map(|i| i - 1).find(|i| same(*i)) {\n        args.swap(i, i + 1);\n    }\n    let call = expr(E::Call(name.clone(), args));")),
    "indices": ("nobody proves that an index in the approved `requires` is inside",
        (APPROVED, "            let mut body = f.body.clone();", "            let mut body = f.body.clone();\n            while let troth_core::source::Exp::Seq(_, rest) = body {\n                body = *rest;\n            }")),
    "last-clause": ("the last clause of `ensures` is lost if there are more than three",
        (PARSER, "            self.expect(\";\")?;\n            (None, itself(&name, &params))", "            self.expect(\";\")?;\n            if ensures.len() > 3 {\n                ensures.pop();\n            }\n            (None, itself(&name, &params))"),
        (PARSER, "        let ensures = self.clauses(\"ensures\")?;", "        let mut ensures = self.clauses(\"ensures\")?;")),
    # `troth contracts` and the manifest
    "payloads": ("`troth contracts` leaves out types that are only in a variant",
        (APPROVED, "        wanted.extend(words_in(&items[i].1));\n", "        if items[i].1[0] != Tok::Sym(\"enum\") {\n            wanted.extend(words_in(&items[i].1));\n        }\n")),
    "partial-number": ("`troth contracts` takes `partial` from the function with the number that it has in the printed file",
        (APPROVED, "    let mut out = String::new();\n    for ((span, words), _) in", "    let mut out = String::new();\n    let mut printed = 0;\n    for ((span, words), _) in"),
        (APPROVED, "        let total = |i: usize| compiled.is_total(i);", "        printed += (words[0] == Tok::Sym(\"fn\")) as usize;\n        let total = |_: usize| compiled.is_total(printed - 1);")),
}

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
