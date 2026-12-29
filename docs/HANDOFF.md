# Handoff: how to continue Troth

For whoever continues the roadmap, agent or person, starting from a clone and nothing else. Written on 2026-12-29.
[ROADMAP.md](../ROADMAP.md) says what comes next, and in which order. This file says how to do it.

If this file and the code disagree, the code is right. Fix the file in the same pull request.

## Where things stand

- `troth prove` works from the text of a program to a verdict by a checker that is proved sound in Lean. All nine
  [examples](../examples) verify, 554 obligations. [PROGRESS.md](../PROGRESS.md) has the tests, reviews and known gaps.
- The last three things that were added: `&mut` parameters, the check that no index in a contract is out of bounds
  ([decision 13](decisions/0013-indices-in-contracts.md)), and the logo. Run `gh pr list` to see whether something still waits.
- There is no native code, no input or output except the arguments and the result of a function, no `&mut` to an element of an
  array, no modules, generics or strings.
- Nobody independent has reviewed Troth. The owner has accepted the [seven rules](../PROGRESS.md#reviews) that say what a verified
  program means, from a summary. That lets the work go on. It isn't a review.

## Before you change anything

1. Read [CLAUDE.md](../CLAUDE.md) (the rules), [ARCHITECTURE.md](../ARCHITECTURE.md) (the parts and what is trusted) and the
   entry of your package below with its "read first". For anything in `formal/`, also [SOUNDNESS.md](../SOUNDNESS.md),
   [SOURCE.md](specification/SOURCE.md) and [CORE.md](specification/CORE.md).
2. Set up, and see everything pass before your first change:

   ```sh
   git config user.email                   # must be the address that the owner wants in public, see "Git"
   export PATH="$HOME/.elan/bin:$PATH"
   (cd formal && python3 ../tools/limit.py --seconds 900 3 lake build)
   python3 tools/limit.py --seconds 600 3 python3 tools/test.py
   # Only if you will change formal/. The second one tests the first, and depends on the text of some files there.
   LEAN_NUM_THREADS=2 python3 tools/limit.py --seconds 900 3 formal/audit.sh
   LEAN_NUM_THREADS=2 python3 tools/limit.py --seconds 900 3 formal/audit_test.sh
   ```

   On a Mac with an M1 and 8 GB, the first three took 16, 74 and 27 seconds and less than 2 GB each. The last was measured only on an
   M3 Pro: 41 seconds and 2.6 GB.

### Memory

The checker has taken down the owner's computer by filling its memory. So every build, test and large input runs under
[tools/limit.py](../tools/limit.py). The number is the limit in GB.

- **8 GB of memory: use 3.** With 16 GB or more, 4 to 6 is fine. It refuses to start unless the limit and 2 GB more are free.
- It runs one job at a time on the whole computer, also across worktrees and agents. A second one waits and says for what.
  So let agents think and write side by side, and expect builds and tests to queue.
- Let inputs grow in steps. `--log FILE` records peak memory, time and why the run ended. Exit code 124 means that
  `limit.py` stopped the job, and its last line says why: memory, time, a computer short of memory, or a signal.
- Don't repeat a run that was stopped before something about it has changed.

## How to work

- **One package, one branch, one pull request.** Small commits that each say why.
- **Never weaken a theorem, a contract or a guarantee to get something through.** If a proof doesn't work out, the checker accepts
  less, and the documents say so.
- **Passing tests are not a proof.** Say "proved" only for what a theorem in `formal/` covers, and "tested" for the rest.
- **A bug that made a wrong claim pass** gets the smallest program that shows it, as a test that fails, before the fix. Keep the
  reproduction, and add an entry in PROGRESS.md.
- **Review.** Whoever wrote a change that matters for soundness doesn't have the last word on it. Give a fresh agent the code and
  the claim, not your conclusion, and ask it to break the claim. Reports and scripts go to `research/reviews/NAME/`, see
  [indices](../research/reviews/indices/README.md) for one. An AI review is worth having, but never call it a human or independent review.
- **Plant bugs.** After writing tests for a change, break the change in 10 to 30 ways and see that the tests notice. Do this in a copy of
  the repository, never in your working tree: a killed script once left a planted bug behind.
- **Which model for what.** The strongest for semantics, proofs and attacks, a medium one for implementation and measurements, a small
  one for mechanical edits. Whoever leads checks all of their work.
- **Research.** Look for existing work before calling something new, and cite only what you have opened.
  [research/INDEX.md](../research/INDEX.md) says how much of each source was read. `reference/`, which some documents name, isn't in
  the repository. [PINS.md](../research/PINS.md) says what belongs there.

**Done** means all of this:

- `tools/test.py` passes, and so do `formal/audit.sh` and `formal/audit_test.sh` if `formal/` changed.
- New behaviour has a true case and a similar false one. What isn't supported gives an error with a stable code.
- The documents that the change makes wrong are right again: usually LANGUAGE_SPEC.md, KNOWN_LIMITATIONS.md, PROGRESS.md, ROADMAP.md,
  [GUIDE.md](GUIDE.md), and SOUNDNESS.md for theorems.
- A choice that would be expensive to change has a [decision record](decisions/README.md). A question that took an experiment has an
  entry in [research/LOG.md](../research/LOG.md), also if the answer was no.
- For a package of its own, a review as above, and its findings fixed or listed.

### What needs a yes

**Always ask the owner** before pushing a branch to GitHub, and before merging anything to `main`. A yes for one doesn't cover the next.

**The roadmap already covers this**, on a branch and without asking again:

- A: calls with `&mut` elements, as long as every program that verifies today keeps its meaning.
- B: the emitter and `rustc`, as an experiment that says "tested, not proved".
- C: the small runner, as a command of its own that the documents call trusted.
- E and F, and the design document of D.
- G, if the meaning of programs stays the same. It is under "Later" in the roadmap, so A to E come first.

**Ask first** for anything else of this kind:

- Building D or anything from H. Show the design first.
- Changing one of the seven rules, or what a program that verifies today means.
- Trusting anything that isn't trusted today, beyond the emitter and the runner above.
- Adding a dependency.
- Using the name Troth for a release. It is provisional.

Everything else is yours to decide. Write down what you chose. The discussion that CONTRIBUTING.md asks for before a new feature is for
people who come from outside.

### Git

- The repository is public. No private addresses, local paths, names of computers or private notes in files, commits or pull requests.
- Commits use the owner's no-reply address. A merge through GitHub doesn't unless you say so, and this has gone wrong once:

  ```sh
  gh pr merge N --merge --match-head-commit SHA --author-email "$(git config user.email)"
  ```

- Never force-push, and never rewrite what has been pushed.
- GitHub's Mac jobs can wait a long time for a machine and then be cancelled. Then the result is "cancelled" and not "failed":
  `gh run rerun ID --failed`. Pushing again cancels the run in progress.

## Work packages

A to E are in the order of the roadmap. **If the owner hasn't said otherwise, start with A.** B can run beside it, because it changes nothing
in `formal/`. C proves something about `Source.lean`, so it should wait for A.
F needs nobody and is a good way to get to know the code. Two packages that both change `formal/` shouldn't run at the same time.

### A. `&mut` to elements of arrays

**Goal.** `swap(&mut a[i], &mut a[j])`, where `i != j` is something to prove.

- **Read first:** [MUTABLE_REFERENCES.md](design/MUTABLE_REFERENCES.md), section 6 "Stage 2" and the cases R3, R4 and R15 in section 10.
  [Decision 12](decisions/0012-mutable-parameters.md) says what was built and how it differs from the design.
- **Do:** evaluate each index once, in textual order with the arguments by value. Then check the bounds, then `i != j` for each pair that
  literals don't decide. Copy the elements in, call, and copy them back. `Place` in `Source.lean` gets a case for an element whose
  index is in a variable, and the lowering reads the element to a temporary and stores it after the call.
- **Files, in one commit, as CLAUDE.md demands:** `formal/Troth/Source.lean`, `Lower*.lean`, the reader in `formal/Main.lean`, SOURCE.md,
  `crates/core/src/source.rs`, `crates/troth/src/tree.rs`. Then `types.rs`, `interp.rs`, and `gen.rs` for random programs.
  Core shouldn't change. If it seems to have to, stop and write down why.
- **Settle first, in the design document:**
  - *Where does `i != j` fail?* `source_run` says that source and core end with the same fault. So the check has to be part of what a call means,
    in `Exp.run`, and the lowering prints the `assert` that does the same. The lowering alone can't add it. If the front end adds it to
    the tree instead, `trothck` can't tell when it is missing.
  - *Who refuses overlaps?* Today core does, because the same variable would get two results (see the comment in `Exp.lower`, case `.call`).
    Elements that are copied to temporaries are different variables, so **`f(&mut a, &mut a[0])` would get past `trothck`**. It needs a check of its own
    in Lean. The check in `types.rs` isn't enough: it is outside of what is proved, and `trothck` doesn't rely on it today.
- **Done when:** the theorems in `formal/Statements.lean` hold for the larger language, with the same axioms. R3 and R4 are errors, R15
  runs and is only verified with `i != j`. The differential test makes such calls, and counts them. `sort.troth` or `array_ops.troth` uses one.
- **Traps:** `interp.rs` and `tree.rs` get this separately, from the text of the design and not from each other. Two indices that are
  equal at run time have to stop an unverified program before the call. The fault of `assert` will do, so no new kind is needed. A
  place without any integer inside has no core variables, and `trothck` can't see its overlaps. `tests/negative/mut_place_element.troth` expects
  today's error `mut-place`.
- **After it:** moves, so that arrays aren't copied. That has no design yet.

### B. Native code

**Goal.** `troth build FILE` turns a verified program into a program that runs fast. Tested, not proved, and it says so.

- **Read first:** [NATIVE_CODE.md](design/NATIVE_CODE.md), above all "What native code has to preserve" and "The first step in detail".
- **Do:** prove the program with `verify::prove`, which ends in `trothck check`, and stop if that fails. Take core from `trothck core`
  (`Checker::core`), so that there is no second lowering. Print one safe Rust function for each core function and let `rustc` compile it.
  Keep every range, bounds and division check and every `assert`.
- **Files:** a new `crates/troth/src/native.rs`, `main.rs`, a new test beside `crates/troth/tests/differential.rs`.
  In `report.rs`, the manifest says `"native_code":"none"`. Nothing in `formal/`.
- **Done when:** all examples and at least 1,500 generated programs give the same results and the same kinds of fault in three ways:
  `interp.rs`, `trothck run` and native. Planted bugs in the emitter are found. Running out of memory or stack ends as `resource`,
  with an exit code of its own. BENCHMARKS.md has first times. Most random programs don't verify, so this test calls the emitter
  directly and not through `troth build`.
- **Traps:** `MIN % -1` is an overflow, where plain `%` on `i128` gives 0. Division by zero is tested before overflow. Two `u64` can
  have a product above 2^127. Both interpreters stop at arrays of 10,000 elements, so larger ones need tests of their own.
  Names from the source never go into the Rust text. One run of `rustc` for each generated program is slow: put many programs into one file.
  Nothing in Rust reads the statements of core yet, so a small reader comes first.
- **Settle first:** CORE.md says that the text of core is printed for people. If `troth build` reads it, that sentence and the tests of the format
  have to change. The design wants `requires` of `main` evaluated before the start, but nothing evaluates formulas natively. A first version
  can refuse such a `main` with an error code. Two examples have one, `bounded` and `ledger`.
- **Open:** is needing `rustc` fine for users, or is this an experiment behind its own command? The proposal is the second.

### C. Input and output

**Goal.** A verified function `step(state, input) -> (state, output)` runs in a loop with real input and output.

- **Read first:** [EFFECTS.md](design/EFFECTS.md), "Step 1".
- **Do:** first get [Effects.lean](../research/models/Effects.lean) and [Link.lean](../research/models/Link.lean) to compile again, see
  the traps. Move `serve`, `serve_sound` and `serve_total` to `formal/`, and their statements to `Statements.lean`. Then write the runner around
  `drive` and `tryEval` in `formal/Main.lean`, and a command in `troth`.
- **Done when:** a small filter from standard input to standard output verifies and runs, a `step` whose `requires` is false stops with a message
  before it is called, and a `partial` step is refused without a flag. SOUNDNESS.md says what is proved, and that the runner is trusted.
- **Traps:** the models compile at commit `8bedcd4` and not today. Since then, `End.done` also carries the final values of the `&mut` parameters,
  `Exp.call` takes a `Place`, and `f.post` takes these values too. `Native.lean` has the same problem, `MutRef.lean` doesn't. The runner must be a
  command of its own, so that `trothck check` doesn't grow.
- **Open:** is the runner part of `trothck` (slow, close to the theorem) or of `troth`? The proposal is `trothck` first. How does a program say that it is done?

### D. Approved contracts that can't be weakened unnoticed

**Goal.** An agent that can't prove a contract must not be able to weaken it without anyone seeing it.

- **Read first:** number 13 in [OPEN_PROBLEMS.md](../research/OPEN_PROBLEMS.md) and the two works that it cites. `Proof::manifest` in
  `crates/troth/src/report.rs` shows which hashes there are already.
- **Do:** write `docs/design/CONTRACT_LOCK.md` first and let the owner read it. **There is no design yet.** It has to answer: what belongs
  to a contract (`requires`, `ensures`, types, every `spec fn` they use, whether the function is total)? Is the text compared or the tree?
  Where is the approved copy, so that whoever edits the program can't edit it too? What does `prove` say about a stronger contract, a new function, or a deleted one?
- **Done when:** for each way to weaken a contract there is a test: a stronger `requires`, a weaker `ensures`, a changed `spec fn`,
  a narrower type, a lost measure, a renamed function.
- **Traps:** this compares and proves nothing, so say so. It doesn't help against a contract that was wrong when it was approved.

### E. The matching engine

**Goal.** The first larger program: orders come in, and trades go out by price and then time. What hurts in writing it decides what comes next.

- **Read first:** `examples/orders.troth`, `examples/ring_buffer.troth`, KNOWN_LIMITATIONS.md.
- **Do:** start with the contract: no order is lost or filled twice, no trade is worse than its limit, the book stays sorted. Then a book of
  fixed size. Arrays hold only integers and booleans (error `array-element`), so either one array for each field, or arrays of structs first (H).
- **Done when:** it verifies with termination, `troth mutate` leaves no survivor that nobody has explained, and a list in the roadmap says what was missing.
- **Needs:** nothing for a first version. A makes it nicer, B makes it fast, and C lets it run on real input.

### F. Small starters

1. **Review the fixes after the review of the index check.** Commits `9a5cdc5` and `32f8d81` have been tested, but nobody except
   their author has read them. Start from the [report](../research/reviews/indices/README.md).
2. `troth run` doesn't say that an index in `requires` is out of bounds. `troth prove` does.
3. `--json` prints nothing on standard output if the exit code is 2.
4. A long chain of `&&` in one clause can be too much for the search: 60 calls of a `spec fn` with 26 parts work, 120 don't.

### G. Specifications that explode

`if`s inside of terms, and uses of different indices, multiply obligations: ten nested calls of a `spec fn` with one `if` take 2 GB. Obligations for the
conjuncts of one formula should share what they have in common. This changes `obsOf` in `formal/Troth/SymExec.lean` and its proof. The
[review](../research/reviews/merged/README.md) has the measurements, and KNOWN_LIMITATIONS.md the cases that have to get better.

### H. A larger language

Arrays of structs, modules, generics, strings, effects in signatures. None has a design. Each starts with one in `docs/design/`, with what
[Rattle and Blood](../research/FEATURE_MATRIX.md) do and what it costs in `formal/`, and with the owner's yes. Arrays of structs come first if E needs them.

## Questions for the owner

Until there is an answer, do what the last column says.

| Question | Until then |
|---|---|
| Native code (B) before `&mut` to elements (A)? B makes Troth useful sooner, A makes programs nicer | The order of the roadmap |
| May `troth build` need `rustc`? | Yes, as an experiment with a label |
| Should the runner of C be in `trothck` first? | Yes |
| Who that knows Lean, and isn't an AI, can read `Source.lean` and `Statements.lean`? | The documents say that nobody has |
| Is Troth the final name? | It is provisional |

## When you stop

Leave a clean working tree. Update PROGRESS.md and the entry of your package here: what is done, what is left, and what you tried that didn't
work. If you stop in the middle, commit on your branch with a message that says so. The next one has only what is in the repository.
