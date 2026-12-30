#!/usr/bin/env python3
"""Plants one bug at a time in what runs `start` and `step` in a loop, and says which test in `tests/serve.rs` notices it.

    python3 tools/limit.py --seconds 170 6 python3 research/reviews/serve/planted.py DIR [NAME..]

As ../elements/planted.py, whose code it uses. The author of the loop wrote it, not a reviewer. A few at a time, please.
"""
import importlib.util, os, sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("planted", os.path.join(HERE, "../elements/planted.py"))
planted = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planted)
EMIT, RUN, MAIN, STEP, TALK, LIMITS = (f"crates/troth/src/{f}.rs" for f in ("native", "native_runtime", "main", "step", "checker", "limits"))
LEAN = "formal/Main.lean"

planted.TESTS = [["serve"]]
planted.BUGS = {
    # `trothck serve`
    "unchecked": ("`trothck` believes that the program is proved", (LEAN, '  unless S.check cs do fail "the program isn\'t proved"\n', "")),
    "any-shape": ("`trothck` takes any types for `step`", (LEAN, "  unless step.stepShape && step.params == [start.ret, bytes] && step.ret == .pair start.ret (.pair bytes .unit) do", "  unless step.stepShape do")),
    "start-requires": ("`requires` of `start` doesn't matter", (LEAN, "unless start.admits true [] do", "unless true do")),
    "state-lost": ("each call gets the first state", (LEAN, "      state := t\n", "      let _ := t\n")),
    "cut-off": ("a chunk may be shorter than it says", (LEAN, "    unless chunk.size == size do", "    unless chunk.size ≤ size do")),
    "no-last-call": ("`step` doesn't see the end of the input", (LEAN, "    let chunk ← input.read size.toUSize\n", "    if size == 0 then break\n    let chunk ← input.read size.toUSize\n")),
    "goes-on": ("the loop goes on after the end of the input", (LEAN, "    if size == 0 then break\n", "")),
    "no-flush": ("the output waits until there is more", (LEAN, "      output.flush\n", "")),
    "refused-ok": ("a call that was refused looks like the end", (LEAN, "for call {call}, so `step` wasn't called\"\n      return 1", "for call {call}, so `step` wasn't called\"\n      return 0")),
    # `troth serve`
    "not-accepted": ("`troth serve` runs what wasn't proved", (MAIN, "        eprint!(\"{}\", proof.text());\n        return Err(ExitCode::from(1));\n", "        eprint!(\"{}\", proof.text());\n")),
    "partial": ("a `step` that may never return needs no flag", (MAIN, "!partial && !compiled.is_total(*f)", "false && !partial && !compiled.is_total(*f)")),
    "step-shape": ("the front end takes any types for `step`", (STEP, "    if next.vals != 2\n", "    if false && next.vals != 2\n"), (STEP, "        || types != ", "        || false && types != "), (STEP, "        || next.ret != ", "        || false && next.ret != ")),
    "start-shape": ("`start` may have parameters", (STEP, "if first.params > 0 {", "if false {")),
    "end-unsaid": ("`trothck` isn't told that the input has ended", (TALK, "trothck.write_all(&frame).is_err() || n == 0", "n == 0 || trothck.write_all(&frame).is_err()")),
    "waits": ("what `step` returns waits for a line break", (TALK, "let mut out = File::from(io::stdout().as_fd().try_clone_to_owned()?);", "let mut out = io::stdout();")),
    "bad-input": ("input that can't be read has ended", (TALK, 'Err(e) => return eprintln!("can\'t read the input: {e}"),\n        };\n        let frame', "Err(_) => 0,\n        };\n        let frame")),
    "time-limit": ("the limit on time is also for the loop", (TALK, "Limits { time: Duration::MAX, ..self.limits }", "self.limits")),
    "start-partial": ("a `start` that may never return needs no flag", (MAIN, "[start, step].into_iter().find(", "[step].into_iter().find(")),
    "start-link": ("`requires` of `start` is ignored", (MAIN, "step_requires.or(start_requires)", "step_requires")),
    "lingers": ("`troth` waits for input when nobody reads the output", (LIMITS, "                    child.kill().and_then(|()| child.wait()).map_err(fail)?;\n                    return Err(format!(\"{name}: {e}\"));", "                    return Err(format!(\"{name}: {e}\"));")),
    # Native programs
    "unlinked": ("`requires` of `step` isn't proved for the loop", (MAIN, "!verify::prove(&linked, &checker, &Default::default()).map_err(failed)?.accepted", "linked.is_empty()")),
    "link-first": ("only the first call is proved to be allowed", (STEP, "tree.iter().cloned().chain(links)", "tree.iter().cloned().chain(links.into_iter().take(1))")),
    "link-next": ("the first call isn't proved to be allowed", (STEP, "tree.iter().cloned().chain(links)", "tree.iter().cloned().chain(links.into_iter().skip(1))")),
    "link-input": ("the second call gets the input of the first", (STEP, "call(Exp::Fst(Exp::Var(3).into()), 2)", "call(Exp::Fst(Exp::Var(3).into()), 1)")),
    "native-state": ("each native call gets the first state", (EMIT, 'format!("s{i} = r{i};\\n")', 'format!("s{i} = s{i}.clone();\\n")')),
    "native-types": ("the state of `start` may have other types than that of `step`", (EMIT, "uses.returned.push((Slot::Ret(start, i), Slot::Ret(step, i)));", "")),
    "native-param": ("a state that `step` returns may have another type than its parameter", (EMIT, "uses.passed.push((Slot::Ret(step, i), Slot::Var(step, funs[step].params[i].0)));", "")),
    "native-end": ("a native program ends before the last call", (EMIT, "         let end = s{state}.is_empty();\\n", "         let end = s{state}.is_empty();\\nif end {{ return Ok(Ok(())); }}\\n")),
    "native-flush": ("a native program keeps its output until there is a line break", (RUN, "    stdout()?.write_all(bytes)\n", "    io::stdout().write_all(bytes)\n")),
    "native-bad-input": ("input that can't be read has ended, in a native program", (RUN, "            Err(e) => return Ok(Err(e)),\n", "            Err(_) => return Ok(Ok(Arr::default())),\n")),
    "native-half": ("a native program reads less than it takes from the input", (RUN, "Arr::copy(&chunk[..n])?", "Arr::copy(&chunk[..n.min(60000)])?")),
}

if __name__ == "__main__":
    sys.exit(planted.main(*sys.argv[1:]))
