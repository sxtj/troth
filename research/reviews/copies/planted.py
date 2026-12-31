#!/usr/bin/env python3
"""Plants one bug at a time in `sink.rs` and in the notes, and says which test notices it.

    python3 tools/limit.py --seconds 300 6 python3 research/reviews/copies/planted.py DIR [NAME..]
    planted.py show NAME       prints sink.rs with that bug, for `sinkcheck`

By a reviewer of the notes about copies, other bugs than in ../native/planted.py, whose code it uses. A few at a time, please.
Works in the repository, in the folder research/reviews/copies.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
EMIT, SINK = "crates/troth/src/native.rs", "crates/troth/src/sink.rs"

planted.TESTS = [["native", "serve"]]
planted.BUGS = {
    "none": ("no bug, so nothing should notice it", (SINK, "    now.reverse();\n", "    now.reverse();\n")),
    # Would compute something else.
    "loop-returns": ("a loop whose body always returns ends the function, also if it runs zero times", (SINK, "ends = blocks == [true, true];", "ends = blocks.iter().all(|ends| *ends);")),
    "rest-order": ("what still waits comes in reverse after each statement", (SINK, "late.extend(rest.into_iter().rev());", "late.extend(rest);")),
    "end-order": ("what waits at the end of a block is assigned in reverse", (SINK, "late.into_iter().map(|l| l.assign)", "late.into_iter().rev().map(|l| l.assign)")),
    "rename-once": ("a variable that waits for one that waits is read too early", (SINK, "late.iter().rev().fold(old, |x, l| if l.x == x { l.y } else { x })", "late.iter().rev().find(|l| l.x == old).map_or(old, |l| l.y)")),
    "loop-changes": ("what a loop changes doesn't count", (SINK, '        Ok(("seq" | "ite" | "while", parts)) => parts.iter().for_each(|s| changes(s, out)),\n', '        Ok(("seq" | "ite", parts)) => parts.iter().for_each(|s| changes(s, out)),\n')),
    "call-first": ("a call changes only its first variable", (SINK, "filter_map(|x| x.num::<Var>().ok())", "filter_map(|x| x.num::<Var>().ok()).take(1)")),
    "return-old": ("a `return` reads the second variable too early", (SINK, "        rename(s, late);\n        if inner", "        if !matches!(s.node(), Ok((\"ret\", _))) {\n            rename(s, late);\n        }\n        if inner")),
    "branch-old": ("a branch or a loop reads the second variable too early", (SINK, "        rename(s, late);\n        if inner", "        if inner.is_empty() {\n            rename(s, late);\n        }\n        if inner")),
    # Would copy more, or say it wrong.
    "moved-label": ("an assignment that waited has the place of the statement that it comes before", (SINK, "            now.push(l.assign);\n", "            let mut assign = l.assign;\n            if let (Sexpr::List(a), Ok((_, [label @ Sexpr::Atom(_), ..]))) = (&mut assign, s.node()) { a[1] = label.clone(); }\n            now.push(assign);\n")),
    # What the loop reads is read in the next round.
    "loop-kept": ("what a loop reads doesn't count", (EMIT, "                looks(body, &mut read);\n", "")),
    # To count too little there, as in a loop inside of the loop, changes no reason: the copy itself reads the array.
    "loop-returned": ("what a loop only returns counts as read", (EMIT, '        Ok(("ret", [_, es])) => {\n            let es = es.list().into_iter().flatten().filter(|e| !matches!(e.node(), Ok(("var", _))));\n            es.for_each(|e| reads(e, out));\n        }\n', "")),
    "loop-proofs": ("what only a proof in a loop looks at counts as read", (EMIT, '        Ok(("prove", _)) => {}\n        Ok(("ret", [_, es])) => {\n', '        Ok(("ret", [_, es])) => {\n')),
    "value-kept": ("an array that is given away later counts as only changed later", (EMIT, "                let last = self.live.insert(x);\n                self.kept.remove(&x);\n", "                let last = self.live.insert(x);\n")),
}

if __name__ == "__main__":
    if sys.argv[1] == "show":
        text = open(os.path.join(planted.ROOT, SINK)).read()
        for f, old, new in planted.BUGS[sys.argv[2]][1:]:
            assert f != SINK or text.count(old) == 1
            text = text.replace(old, new) if f == SINK else text
        print(text, end="")
    else:
        sys.exit(planted.main(*sys.argv[1:]))
