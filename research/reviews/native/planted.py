#!/usr/bin/env python3
"""Plants one bug at a time in what makes native programs, and says which test in `tests/native.rs` notices it.

    python3 tools/limit.py --seconds 300 6 python3 research/reviews/native/planted.py DIR [NAME..]

As ../elements/planted.py, whose code it uses. The author of native code wrote it, not a reviewer. A few at a time, please.
Not planted: a runtime that doesn't count memory, because the test would then really use 8 GB.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
EMIT, RUN, MAIN, UNREAD, SINK = (f"crates/troth/src/{f}.rs" for f in ("native", "native_runtime", "main", "unread", "sink"))

planted.TESTS = [["native"]]
planted.BUGS = {
    # Numbers.
    "op-type": ("the type for an operation has room for the result only", (EMIT, "word(&[a.range, b.range, range])?", "word(&[range])?")),
    "op-result": ("the type for an operation has room for the operands only", (EMIT, "word(&[a.range, b.range, range])?", "word(&[a.range, b.range])?")),
    "cast-type": ("a cast truncates before it looks at the range", (EMIT, "word(&[a.range, range])?", "word(&[range])?")),
    "cmp-type": ("a comparison truncates its right side", (EMIT, "let ty = word(&[a.range, b.range])?;", "let ty = word(&[a.range])?;")),
    "item-small": ("elements are stored in a type that is too small", (EMIT, "ranges.iter().all(|(lo, hi)| t.1 <= *lo && *hi <= t.2)", "ranges.iter().all(|(_, hi)| *hi <= t.2)")),
    "less": ("`<` is `<=`", (EMIT, '["<=", "<", "=="]', '["<=", "<=", "=="]')),
    "strict-and": ("`&&` evaluates both sides", (EMIT, '"({} && {})"', '"({} & {})"')),
    "strict-or": ("`||` evaluates both sides", (EMIT, '"({} || {})"', '"({} | {})"')),
    "fit-high": ("the highest number is outside of its range", (RUN, "if lo <= n && n <= hi", "if lo <= n && n < hi")),
    "fit-low": ("nothing is below its range", (RUN, "if lo <= n && n <= hi", "if n <= hi")),
    "rem-quotient": ("`%` doesn't look at the quotient", (RUN, "    div(a, b, lo, hi)?;\n", "    if b == W::default() { return Err(Stop::DivZero) }\n")),
    "rem-result": ("`%` doesn't look at its result", (RUN, "exact(a.rem(b), lo, hi)", "a.rem(b).ok_or(Stop::Overflow)")),
    "div-zero": ("dividing by zero is an overflow", (RUN, "if b == W::default() { Err(Stop::DivZero) } else { exact(a.div(b), lo, hi) }", "exact(a.div(b), lo, hi)")),
    "div-round": ("division rounds down", (RUN, "self.checked_div(b)", "self.checked_div_euclid(b)")),
    # Order.
    "args-swapped": ("arguments and results in reverse", (EMIT, "tuple(values.into_iter().rev())", "tuple(values.into_iter())")),
    "call-results": ("the results of a call go to the variables in reverse", (EMIT, "xs.iter().zip(&sig.rets).enumerate()", "xs.iter().rev().zip(&sig.rets).enumerate()")),
    "fill-order": ("the length of a new array is evaluated before its element", (EMIT, 'format!("let (e, n) = ({e}, {n});\\n{drops}', 'format!("let (n, e) = ({n}, {e});\\n{drops}')),
    "store-order": ("the element is evaluated before its index", (EMIT, 'format!("v{a}.put({i}, {e})?;\\n{after}")', 'format!("let e = {e}; v{a}.put({i}, e)?;\\n{after}")')),
    "no-assert": ("`assert` does nothing", (EMIT, '("skip", []) | ("prove", [_, _])', '("skip", []) | ("assert", [_, _]) | ("prove", [_, _])')),
    "no-return": ("a missing `return` is a failed `assert`", (EMIT, "{body}Err(Stop::NoReturn)", "{body}Err(Stop::Assert)")),
    # Arrays that are moved.
    "always-moved": ("an array is moved although it is read later", (EMIT, 'format!("v{x}.clone()")', 'format!("std::mem::take(&mut v{x})")')),
    "never-moved": ("arrays are always copied", (EMIT, "(false, false) if last =>", "(false, false) if last && false =>")),
    "call-live": ("a variable that a call assigns counts as read later", (EMIT, "if !self.live.remove(x) && matches!(want", "if !self.live.contains(x) && matches!(want")),
    "branch-live": ("what the other branch reads counts as unread", (EMIT, "                self.live.extend(&branches[0].1);\n", "")),
    "loop-live": ("what the next round reads counts as unread", (EMIT, "            live.extend(round);\n", "")),
    "store-live": ("a store doesn't need the other elements", (EMIT, "            live.extend(x.num::<Var>());\n", "")),
    "loop-copies": ("whatever a loop reads counts as read in the next round", (EMIT, "            needs(body, &mut round);\n", "            reads(body, &mut round);\n")),
    "ints-late": ("an array is copied because an integer after it reads it", (EMIT, "first |= !taken.is_disjoint(&now);", "")),
    "ints-swapped": ("integers that come first are evaluated in reverse", (EMIT, "before.into_iter().rev().collect::<String>()", "before.into_iter().collect::<String>()")),
    "unread": ("a copy that nobody reads is made", (EMIT, "if !self.live.remove(&x) && matches!(ty, Ty::Arr(..)) {", "if !self.live.remove(&x) && false {")),
    # Arrays that are borrowed.
    "never-borrowed": ("a function that only reads an array gets a copy", (EMIT, "f.refs = f.arrays().filter(", "f.refs = f.arrays().take(0).filter(")),
    "borrowed-live": ("an array is moved although another argument is a reference to it", (EMIT, "            self.array_exp(e)?;\n        }\n        let after", "            self.array_exp(e)?;\n            self.live.clear();\n        }\n        let after")),
    "passed-on": ("a parameter that is passed on to be changed is borrowed", (EMIT, "            next.extend(others.get(&x).into_iter().flatten());\n", "")),
    "same-owned": ("a parameter that is moved to a variable which is changed is borrowed", (EMIT, "    uses.same.iter().for_each(|(x, y)| groups.join(*x, *y));\n", "")),
    # Arrays that are dropped at once.
    "all-stay": ("arrays stay until the function returns", (EMIT, 'map(|x| format!("drop(v{x});\\n"))', 'map(|x| format!("// v{x}\\n"))')),
    "reads-stay": ("an array stays during a call although only an integer before it reads it", (EMIT, "collect::<String>() + &self.drop_last();", "collect::<String>();\n        self.last.clear();")),
    "store-stays": ("an array stays during a store although only the element comes from it", (EMIT, "{drops}v{a}.put(i, e)?;\\n{after}", "v{a}.put(i, e)?;\\n{drops}{after}")),
    "branch-stays": ("a branch or a round of a loop keeps what it doesn't need", (EMIT, "self.drops(before.difference(live).copied()) + block", "block.into()")),
    "loop-stays": ("what only a loop reads stays after it", (EMIT, '{{\\n{body}}}\\n{drops}"', '{{\\n{body}}}\\n"')),
    "result-stays": ("a result that nobody reads stays", (EMIT, 'writeln!(text, "drop(r{i});").unwrap();', "")),
    "loop-works": ("what a loop does again counts as over", (EMIT, "                self.works |= works(body);\n", "")),
    "branch-works": ("only the first branch counts as doing something", (EMIT, "self.works = branches.iter().any(|b| b.2);", "self.works = branches[0].2;")),
    "given-circle": ("a recursive function borrows arrays that nobody else needs", (EMIT, "if !is_ref && (circle || changes && shared(x))", "if !is_ref && changes && shared(x)")),
    "given-self": ("only a function that calls itself counts as recursive", (EMIT, "sig.circle == self.this.circle", "std::ptr::eq(sig, self.this)")),
    "given-changes": ("a function borrows an array and changes another owner of it", (EMIT, "if !is_ref && (circle || changes && shared(x))", "if !is_ref && circle")),
    "given-next": ("only one function gets the array at a time, and not those that it passes it to", (EMIT, "            onward.extend(found.onward.drain(..));\n", "")),
    # Arrays that are shared.
    "never-shared": ("no array can have several owners", (EMIT, "            share(&mut funs, &uses, &copied);\n", "")),
    "share-same": ("a variable that gets a shared array isn't shared", (EMIT, "uses.same.iter().chain(&uses.passed).chain", "uses.passed.iter().chain")),
    "share-passed": ("a parameter that gets a shared array isn't shared", (EMIT, "uses.same.iter().chain(&uses.passed).chain", "uses.same.iter().chain")),
    "share-returned": ("a result that is a shared array isn't shared", (EMIT, ".chain(&uses.returned).filter(", ".filter(")),
    # Arrays that go to another variable as late as possible.
    "sink-never": ("arrays go there at once", (EMIT, "        program.iter_mut().for_each(sink::sink);\n", "")),
    "sink-assign": ("an assignment changes nothing", (SINK, '("assign" | "assignb" | "store" | "fill", [_, x, ..])', '("assignb" | "store" | "fill", [_, x, ..])')),
    "sink-store": ("a store changes nothing", (SINK, '("assign" | "assignb" | "store" | "fill", [_, x, ..])', '("assign" | "assignb" | "fill", [_, x, ..])')),
    "sink-fill": ("a new array changes nothing", (SINK, '("assign" | "assignb" | "store" | "fill", [_, x, ..])', '("assign" | "assignb" | "store", [_, x, ..])')),
    "sink-call": ("a call changes nothing", (SINK, "out.extend(xs.list().into_iter().flatten().filter_map(|x| x.num::<Var>().ok()))", "drop(xs)")),
    "sink-inner": ("what a branch or a loop changes doesn't count", (SINK, '        Ok(("seq" | "ite" | "while", parts)) => parts.iter().for_each(|s| changes(s, out)),\n', "")),
    "sink-from": ("the first variable may change", (SINK, " || changed.contains(&l.y)", "")),
    "sink-to": ("the second variable may change", (SINK, "changed.contains(&l.x) || ", "")),
    "sink-reads": ("a branch or a loop reads the second variable too early", (SINK, " || needed.contains(&l.x)", "")),
    "sink-condition": ("the condition of a loop reads the second variable too early", (SINK, "            reads(b, out);\n            looks(body, out);\n", "            let _ = b;\n            looks(body, out);\n")),
    "sink-chain": ("what an assignment reads isn't there yet", (SINK, "            needed.insert(l.y);\n", "")),
    "sink-order": ("assignments that wait for each other come in reverse", (SINK, "    now.reverse();\n", "")),
    "sink-rename": ("a variable that waits for one that waits is read", (SINK, "late.iter().rev().fold(", "late.iter().fold(")),
    "sink-lost": ("nothing is assigned at the end of a block", (SINK, "    if !ends {", "    if false {")),
    "sink-ended": ("something is assigned after a `return`", (SINK, "    if !ends {", "    if true {")),
    "sink-one-way": ("a branch that returns ends both", (SINK, "blocks == [true, true]", "blocks.contains(&true)")),
    # Notes about copies.
    "note-forgotten": ("some copies aren't in the list, such as those in a `return`", (EMIT, "self.copied.push(Copied {", "if self.works { self.copied.push(Copied {"), (EMIT, "label: self.label, why });", "label: self.label, why }); }")),
    "note-label": ("a copy in a `return` has the place of the statement after it", (EMIT, 'if let ("assign" | "call" | "ret", [label, ..])', 'if let ("assign" | "call", [label, ..])')),
    "note-twice": ("an array that is needed twice is read later", (EMIT, '"it is needed twice here"', '"it is read again later"')),
    "note-store": ("a store reads the array", (EMIT, "                    self.kept.insert(a);\n", "")),
    "note-branches": ("only the second branch says whether an array is read", (EMIT, "                self.kept = kept(&starts);\n", "")),
    "note-loop": ("a loop reads whatever it needs", (EMIT, "self.kept = kept(&[(after, kept_after), (start, std::mem::take(&mut self.kept))]);", "drop((start, kept_after)); self.kept.clear();")),
    "note-return": ("a `&mut` parameter is read at the end", (EMIT, "                self.kept = es.iter().filter_map(var).collect();\n", "                self.kept = es.iter().filter_map(var).take(0).collect();\n")),
    "note-unused": ("functions that nobody calls count", (EMIT, ".filter(|(i, _)| !reached.contains(i))", ".filter(|_| false)")),
    "note-each": ("each array in one place has a note", (EMIT, "    places.dedup_by_key(|d| d.span.start);\n", "")),
    "note-order": ("notes aren't in the order of the source", (EMIT, "    places.sort_by_key(|d| d.span.start);\n", "")),
    "copies-loop": ("a program that runs in a loop has no notes", (EMIT, "return Ok((program(&[part], start), copies));", "return Ok((program(&[part], start), copies.into_iter().take(0).collect()));")),
    "copies-allowed": ("`--no-copies` prints errors and makes the program", (MAIN, "if no_copies && !copies.is_empty() {", "if false {")),
    "copies-name": ("`--no-copies` can be the name of the program", (MAIN, 'if ![file, out].contains(&"--no-copies") ', "")),
    # What only proofs need.
    "proof-never": ("nothing is left out", (EMIT, "        if verified {\n", "        if false {\n")),
    "proof-always": ("something is left out of programs that aren't verified", (EMIT, "        if verified {\n", "        if true {\n")),
    "proof-build": ("nothing is left out of a program that is built", (EMIT, "functions_and_copies(core, &[main], true)?", "functions_and_copies(core, &[main], false)?")),
    "proof-partial": ("a call that may never return is left out", (UNREAD, "== Some(&true) =>", "!= None =>")),
    "proof-first": ("only the first variable that a call changes counts", (UNREAD, "=> xs.list().ok(),", "=> xs.list().ok().map(|xs| &xs[..xs.len().min(1)]),")),
    "proof-any": ("a call is left out if nobody needs one of the variables that it changes", (UNREAD, "!xs.iter().any(is_needed)", "!xs.iter().all(is_needed)")),
    "proof-sources": ("what a needed variable is made of isn't needed", (UNREAD, "                next.extend(self.sources.get(&x).into_iter().flatten());\n", "")),
    "proof-if": ("the condition of an `if` isn't needed", (UNREAD, '            ("ite", [_, b, s, t]) => {\n                reads(b, &mut self.needed);\n', '            ("ite", [_, _, s, t]) => {\n')),
    "proof-while": ("the condition of a loop isn't needed", (UNREAD, '            ("while", [_, b, .., body]) => {\n                reads(b, &mut self.needed);\n', '            ("while", [.., body]) => {\n')),
    "proof-invariant": ("what an invariant reads is needed", (UNREAD, '            ("while", [_, b, .., body]) => {\n                reads(b, &mut self.needed);\n', '            ("while", [_, parts @ .., body]) => {\n                parts.iter().for_each(|e| reads(e, &mut self.needed));\n')),
    "proof-return": ("what is returned isn't needed", (UNREAD, "            _ => parts.iter().for_each(|e| reads(e, &mut self.needed)),", "            _ => {}")),
    "proof-store": ("a store is never left out", (UNREAD, '("assign" | "assignb" | "store" | "fill", [_, x, ..])', '("assign" | "assignb" | "fill", [_, x, ..])')),
    "proof-loop": ("the body of a loop isn't looked at", (UNREAD, "                self.look(body);\n", "")),
    # Memory and stack.
    "results-free": ("the memory for results isn't counted", (RUN, "        reserve(a.len().checked_mul(size_of::<i128>()))?;\n", "")),
    "no-enter": ("nothing looks at the stack", (EMIT, "if f.calls.is_empty() {", "if true {")),
    "never-freed": ("memory isn't given back", (RUN, "        USED.store(USED.load(Relaxed) - size_of_val(&**self), Relaxed);\n", "")),
    "copy-free": ("the memory for a copy isn't counted", (RUN, "        reserve(Some(size_of_val(items)))?;\n", "")),
    # The program around it.
    "unverified": ("programs are built without a proof", (MAIN, "    if !proof.report.accepted {\n        return Err(ExitCode::from(1));\n    }\n    let failed", "    let failed")),
    "ignored-requires": ("`requires` of `main` is ignored", (EMIT, "if let Some(clause) = f.requires.first()", "if let Some(clause) = f.requires.first().filter(|_| false)")),
    "in-place": ("`rustc` gets the name of the program", (EMIT, 'let made = folder.join("program");', "let made = out.to_path_buf();"), (EMIT, "    place(&made, out)?;\n", "")),
    "keeps-symbols": ("a program has the symbols of the linker, with folders", (EMIT, 'rustc.arg("-Cstrip=symbols").arg(', "rustc.arg(")),
    "names-folder": ("a program names the folder of `rustc`", (EMIT, '    rustc.arg(format!("--remap-path-prefix={sysroot}=rust"));\n', "")),
    "param-range": ("arguments may be too large", (RUN, "self.lo <= *n && *n <= self.hi", "self.lo <= *n")),
    "param-last": ("the last character of an array may be anything", (RUN, "strip_suffix(']')?", "strip_suffix(|_: char| true)?")),
    "show-half": ("the variants of an enum are mixed up", (EMIT, 'if r[{next}].int() == 0', 'if r[{next}].int() != 0')),
    "show-bool": ("booleans are printed as numbers", (EMIT, "types::Ty::Arr(t) => **t == types::Ty::Bool,\n        t => *t == types::Ty::Bool,", "types::Ty::Arr(t) => **t == types::Ty::Bool,\n        _ => false,")),
    "show-bools": ("booleans in arrays are printed as numbers", (EMIT, "types::Ty::Arr(t) => **t == types::Ty::Bool,\n        t => *t == types::Ty::Bool,", "t => *t == types::Ty::Bool,")),
    "exit-resource": ("running out of memory looks like a fault", (RUN, "Ok(Err(Stop::Resource)) => fail(3,", "Ok(Err(Stop::Resource)) => fail(1,")),
}

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
