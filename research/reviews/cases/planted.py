#!/usr/bin/env python3
"""Mistakes on purpose, in a copy of the repository, and whether the tests notice them.

    export COPY=COPY_OF_THIS_COMMIT      never the repository itself
    python3 tools/limit.py --seconds 500 6 python3 research/reviews/cases/planted.py [NAME..]

First the tests that came with the change, and if they notice nothing, the others that look at what `troth prove` says. Those that are left out
compare runs: `differential`, `claims`, `native`, `serve` and `frontend`.
"""
import os, re, subprocess, sys, time

COPY, HERE = os.environ["COPY"], os.path.abspath(os.path.join(os.path.dirname(__file__), "../../.."))
assert os.path.realpath(COPY) != os.path.realpath(HERE)
CHECKER, SHA, VERIFY, MAIN, LOWER, SPEC = "crates/troth/src/checker.rs", "crates/troth/src/sha256.rs", "crates/troth/src/verify.rs", "formal/Main.lean", "formal/Troth/Lower.lean", "formal/Troth/LowerSpec.lean"
PLANTED = {
    "nothing": [],
    # The reader
    "same can be too large": [(CHECKER, "if same > known.len() {", "if false {")],
    "nothing is forgotten": [(CHECKER, "    known.truncate(same);\n", "")],
    "off by one in Rust": [(CHECKER, "known.truncate(same);", "known.truncate(same.max(1) - 1);")],
    "no `same` is `same 0`": [(CHECKER, """    if hyps.len() < 2 || hyps[0].atom() != Ok("same") {
        return Err(bad());
    }
    let same: usize = hyps[1].num()?;
    hyps.drain(..2);
""", """    let mut same: usize = 0;
    if hyps.len() >= 2 && hyps[0].atom() == Ok("same") {
        same = hyps[1].num()?;
        hyps.drain(..2);
    }
""")],
    "the goal is known": [(CHECKER, "&known[..known.len() - 1]);\n    let id", "&known[..]);\n    let id")],
    "a formula is repeated": [(CHECKER, "std::mem::take(&mut ob.hyps).into_iter().for_each(&mut add);", "std::mem::take(&mut ob.hyps).into_iter().for_each(&mut add);\n    if same == 2 { add(ob.goal.clone()); }")],
    # Names
    "the name has only the goal": [(CHECKER, "known.last().map_or(Sha256::default(), |k| k.1.clone())", "Sha256::default()")],
    "the name has no goal": [(CHECKER, "let (hash, hyps) = (&known[known.len() - 1].1,", "let (hash, hyps) = (&known[known.len().max(2) - 2].1,")],
    "the hash skips a part": [(SHA, "        self.rest.extend(data);\n", "        if !self.rest.is_empty() && data.len() > 64 {\n            return;\n        }\n        self.rest.extend(data);\n")],
    "no zeros at 56": [(SHA, "(119 - self.len as usize % 64) % 64", "(119 - self.len as usize % 64) % 64 % 63")],
    "bits and not bytes": [(SHA, "self.len += data.len() as u64;", "self.len = data.len() as u64;")],
    # The report
    "a message shows another obligation": [(VERIFY, "for (c, ob) in obs.iter_mut().zip(vcgen.iter()?).filter(|(c, _)| c.verdict != Verdict::Ok) {", "for (c, ob) in obs.iter_mut().filter(|c| c.verdict != Verdict::Ok).zip(vcgen.iter()?) {")],
    # The printer
    "off by one in Lean": [(MAIN, "let same := common known o.hyps 0", "let same := common known o.hyps 0 - 1"), (MAIN, 's!"same {same}"', 's!"same {same + 1}"')],
    "one is left out": [(MAIN, "(o.hyps.drop same).map", "(o.hyps.drop (same + 1)).map")],
    "goals don't count": [(MAIN, "known := o.hyps ++ [o.goal]", "known := o.hyps ++ [.lit true]")],
    "all are the same": [(MAIN, "if withPtrEq p q (fun _ => p == q) (by simp) then", "if p == p && q == q then")],
    # The lowering
    "swapped branches": [(LOWER, "| some true => a.prune gs\n    | some false => b.prune gs", "| some true => b.prune gs\n    | some false => a.prune gs")],
    "false isn't remembered": [(LOWER, "(b.prune ((p, false) :: gs))", "(b.prune gs)"), (SPEC, "exact ihb (by simpa [hp] using h)", "exact ihb h")],
    "only the innermost": [(LOWER, "(a.prune ((p, true) :: gs)) (b.prune ((p, false) :: gs))", "(a.prune [(p, true)]) (b.prune [(p, false)])"),
                           (SPEC, "exact iha (by simpa [hp] using h)", "exact iha (by simp [hp])"), (SPEC, "exact ihb (by simpa [hp] using h)", "exact ihb (by simp [hp])")],
    "only at the end": [(LOWER, "Option Cases := (c.each k).map (·.prune [])", "Option Cases := c.each k"),
                        (SPEC, "  simp only [Cases.bind, Option.map_eq_some_iff] at h\n  obtain ⟨c', hc, rfl⟩ := h\n  obtain ⟨e, he, h'⟩ := Cases.each_eval (α := α) (ρ := ρ) hc\n  exact ⟨e, he, (Cases.prune_pick (by simp)).trans h'⟩", "  exact Cases.each_eval h")],
    "not at the end": [(LOWER, "Option Form := (c.prune []).under []", "Option Form := c.under []"),
                       (SPEC, "  rw [Cases.under_eval h, Cases.eval, Cases.prune_pick (by simp), ← Cases.eval]\n  simp\n", "  rw [Cases.under_eval h]\n  simp\n")],
}
NEW_TESTS = ["short_obligations", "a_broken_checker", "the_same_condition", "known_answers"]


def sh(cmd, dir=COPY):
    out = subprocess.run(cmd, shell=True, cwd=dir, capture_output=True, text=True, env={**os.environ, "PATH": os.path.expanduser("~/.elan/bin:") + os.environ["PATH"]})
    return out.returncode, out.stdout + out.stderr


def failed(text): return sorted(set(re.findall(r"^test (\S+) \.\.\. FAILED", text, re.M))) or [l for l in text.splitlines() if "error" in l][:2]


def restore():
    """The files as they are here. A run that was stopped may have left a mistake."""
    for file in {f for changes in PLANTED.values() for f, _, _ in changes}:
        text = open(f"{HERE}/{file}").read()
        if open(f"{COPY}/{file}").read() != text: open(f"{COPY}/{file}", "w").write(text)


for name in sys.argv[1:] or PLANTED:
    restore()
    start = time.monotonic()
    for file, old, new in PLANTED[name]:
        text = open(path := f"{COPY}/{file}").read()
        assert text.count(old) == 1, (name, file, text.count(old))
        open(path, "w").write(text.replace(old, new))
    code, out = sh("lake build", COPY + "/formal")
    if code:
        print(f"{name:36} Lean doesn't accept it: {[l for l in out.splitlines() if 'error:' in l][0][:120]}", flush=True)
        continue
    code, out = sh("cargo test --release -q -p troth --no-run 2>&1 && cargo test --release -p troth -- " + " ".join(NEW_TESTS))
    where = "noticed by the new tests"
    if not code:
        code, out = sh("cargo test --release --no-fail-fast -p troth --lib --test checker --test proofs --test corpus --test hostile")
        where = "noticed only by older tests"
    print(f"{name:36} {where + ': ' + ', '.join(failed(out)[:5]) if code else 'NOT NOTICED'}  {time.monotonic() - start:.0f} s", flush=True)
restore()
