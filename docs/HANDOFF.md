# Handoff: how to continue Troth

For whoever continues the roadmap, agent or person, starting from a clone and nothing else. Written on 2026-12-29, brought up to date on 2026-12-30.
[ROADMAP.md](../ROADMAP.md) says what comes next, and in which order. This file says how to do it.

If this file and the code disagree, the code is right. Fix the file in the same pull request.

## Where things stand

- `troth prove` works from the text of a program to a verdict by a checker that is proved sound in Lean. All nine
  small [examples](../examples) verify, 557 obligations, and so do a [matching engine](design/MATCHING_ENGINE.md), 1,332, and a [lexer and a parser](../frontend/README.md) of Troth, 15,317. [PROGRESS.md](../PROGRESS.md) has the tests, reviews and known gaps.
- The last things that were added: programs that read and write ([decision 16](decisions/0016-programs-that-run-in-a-loop.md)), named constants and byte literals, a search that needs
  fewer lemmas ([log](../research/LOG.md#14-can-the-search-do-without-lemmas)), the parser in Troth, the matching engine, and arrays of structs ([decision 17](decisions/0017-arrays-of-structs-are-columns.md)). Then enums in elements, literals of structs, `&mut a[i].x`, and `permutation` of structs, which changed core and four rules of the checker ([decision 18](decisions/0018-core-compares-tables.md)). Then approved contracts ([decision 19](decisions/0019-approved-contracts-are-proved-again.md)), which only their author has read so far. Run `git fetch`, and `gh pr list` if there is `gh`, to see what is on `main`.
- Native code is an experiment that is tested and not proved. There are no modules, generics or strings.
- Only their author has read the changes that followed the [review of the matching engine](../research/reviews/matching/README.md): the contract of `apply`, `write`, and the tests against the second engine. The same is true of the fixes after the two [reviews of arrays of structs](../research/reviews/arrays_of_structs/README.md).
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

   On a Mac with an M1 and 8 GB, the tests took 216 seconds and 2.3 GB on 2026-12-30, the audit 30 seconds and 1.8 GB, and the test of the audit 65 seconds and 2.8 GB. The last one
   nearly needs the whole limit, so close other programs first. With an M3 Pro, it needed 3.3 GB, before permutations of structs and after, and stops with a limit of 3. Give it 5 there. On the M1, nobody has measured it since.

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

- B: the emitter and `rustc`, as an experiment that says "tested, not proved".
- C: the small loop, as a command of its own that the documents call trusted (done).
- E and F, and D as [its design](design/CONTRACT_LOCK.md) says.
- G, if the meaning of programs stays the same. It is under "Later" in the roadmap, so A to E come first.

**Ask first** for anything else of this kind:

- Building anything from H, or more than the [designs](design) recommend. Show the design first.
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

- `main` takes only pull requests whose tests pass on Linux and macOS, with `audit`. Nobody can skip that. It also wants the owner's approval, which
  the owner can't give to their own pull request. For those, add `--admin` to the command above, after the owner said yes.

- Never force-push, and never rewrite what has been pushed.
- GitHub's Mac jobs can wait a long time for a machine and then be cancelled. Then the result is "cancelled" and not "failed":
  `gh run rerun ID --failed`. Pushing again cancels the run in progress.

## Work packages

A, B, C and E are done. **If the owner hasn't said otherwise, go on in this order:**

1. **What the three designs of 2026-12-30 recommend**: [approved contracts](design/CONTRACT_LOCK.md) (D, built, and a review comes next), [permutations](design/PERMUTATIONS.md), and [notes about copies](design/MOVES.md). Each says what to build and what not.
2. **Samples that satisfy `requires`** (at the end of E). It needs no yes.
3. **F**, in any order.

F needs nobody and is a good way to get to know the code. Two packages that both change `formal/` shouldn't run at the same time.

### A. `&mut` to elements of arrays: done

`swap(&mut a[i], &mut a[j])` works, and `i != j` is an obligation. [Decision 14](decisions/0014-elements-as-mutable-arguments.md) says how, and
[PROGRESS.md](../PROGRESS.md) what was tested and reviewed. What this entry didn't say, in case you do something similar:

- The arguments by value have to be in variables before the bounds checks (`arguments` in `Lower.lean`). Otherwise
  `f(1 / d, &mut a[i])` has another fault in core than in the source.
- A place that holds the index of another place overlaps with it too, because the store after the call reads the index again.
- The typed tree kept the values and the places of a call apart, and so lost their order. Now it keeps the arguments as written.
- `mutate.rs`, `report.rs` and `Expr::leaves` in `types.rs` also look at the arguments of a call.

**After it:** moves, so that arrays aren't copied. [MOVES.md](design/MOVES.md) is the design. It advises to show where an array is copied, and not to change the language.

### B. Native code: built as an experiment

`troth build FILE PROGRAM` proves the file and then makes a native program: core as safe Rust, compiled by `rustc`. Tested, not proved.
[Decision 15](decisions/0015-native-code-through-rust.md) says how it works and what is trusted, [PROGRESS.md](../PROGRESS.md) what was tested,
and [BENCHMARKS.md](../BENCHMARKS.md#native-code) has first times.

- **Files:** `native.rs` (the printer), `native_runtime.rs` (Rust text that is put in front of each program), `tests/native.rs`. Core is read
  from the text that `trothck core` prints, so a change of that format changes `native.rs` too.
- **To test more:** `FIRST=5000 PROGRAMS=600 cargo test -p troth --test native random`, with `OPTIMIZE=1` for `rustc -O`. The script
  `research/reviews/native/planted.py` plants bugs.
- **Left out:** `requires` of `main` (error `native-requires`), so `bounded` and `ledger` can't be built. It would take native code for formulas. The
  evidence of `troth prove` still says `"native_code":"none"`, because that command makes none.
- **If speed matters:** three of the four programs in `benchmarks/native/` take as long as Rust, or up to a fifth longer. Recursion takes half as long again, about half of that for looking at the stack. An array that is copied anywhere is slower everywhere. Leaving out a check
  because it was proved is a new decision.

### C. Input and output: works for bytes

`troth serve FILE` proves a file and then runs its functions `start() -> S` and `step(s: S, input: [u8]) -> (S, [u8])` on standard input and output, in the Lean
semantics. `troth build` makes a native program of them. [Decision 16](decisions/0016-programs-that-run-in-a-loop.md) says how it works and what is trusted.

- **Files:** `serve` in `formal/Main.lean`, the theorems in [Serve.lean](../formal/Troth/Serve.lean) and [Link.lean](../formal/Troth/Link.lean), `step.rs`, `Checker::serve`, `serve` in `native.rs`, `tests/serve.rs`,
  [examples/loops/](../examples/loops). `research/reviews/serve/planted.py` plants bugs.
- **Left out:** ending before the input does, files and exit codes.
- **Trap:** `research/models/Native.lean` compiles at commit `8bedcd4` and not today, because `End.done` now also carries the final values of the
  `&mut` parameters. The other models compile.

### D. Approved contracts that can't be weakened unnoticed: built

`troth contracts FILE FUNCTION..` prints contracts, and `troth prove FILE --approved APPROVED` proves that a program still meets them. For each approved function, `trothck` checks one more that has the approved contract and only calls the new function.
[Decision 19](decisions/0019-approved-contracts-are-proved-again.md) says how, [the design](design/CONTRACT_LOCK.md) why, and [the guide](GUIDE.md#contracts-that-stay-as-they-were-approved) how to use it.

- **Files:** `approved.rs`; `parser::approved`; `origin`, `obligations` and `manifest` in `report.rs`; `Options` in `main.rs`; `tests/approved.rs`. [planted.py](../research/models/contract_lock/planted.py) plants bugs.
- **Left:** a review, since only the author has read it. A test with an agent that gets a program with a mistake and an approved contract, and has to make the check pass.
- **Left out:** `--approved` for `troth build` and `troth serve`, and types that may grow.
- **Trap:** the source tree has no names of types and no order of values and `&mut` parameters. What the tree doesn't show has to be compared in the typed programs, before the trees are joined. Whoever adds a new kind of type has to add it to `definitions`.
- **Trap:** the added functions come after those of the program. Whatever looks at all functions of a proof has to know that (`origin` in `report.rs`), or it takes the wrong file for a message.
- **Trap:** it doesn't help against a contract that was wrong when it was approved, or if the agent can edit the approved file.

### E. The matching engine: done

[examples/loops/matching.troth](../examples/loops/matching.troth), with [its description](design/MATCHING_ENGINE.md) and a [review](../research/reviews/matching/README.md). [ROADMAP.md](../ROADMAP.md#what-the-matching-engine-said) says what was missing in the
language, and [the log](../research/LOG.md#16-what-does-a-program-with-a-state-that-has-to-stay-valid-cost) what the mutants showed.

- **Left out:** any proof about the text, several instruments, owners, orders that never wait.

**Next: samples that satisfy `requires`**, item 2 of that list. It needs no yes, since nobody has to trust samples.

- **Goal.** `troth prove` and `troth mutate` run functions on arguments that satisfy `requires`, also if those are as special as a sorted book.
- **Read first:** `crates/troth/src/sample.rs`, where `sample` makes the arguments up, `mutate.rs`, which uses them, and the numbers in [the log](../research/LOG.md#16-what-does-a-program-with-a-state-that-has-to-stay-valid-cost).
- **An idea, not tried:** take arguments from calls. What `start` and `order` return is a book, so the results of functions, and the arguments that they pass on, can be samples for others of the same type.
- **Done when:** the functions about the book no longer get the warning that nothing may satisfy their contract, and fewer than 387 of the engine's 673 mutants are unknown. Give both numbers before and after, and the times of `troth prove` on all examples.
- **Traps:** a contract that nothing satisfies must still get the warning. The same file must give the same samples each time. Samples must never decide a verdict: that is the exit code of `trothck check`.

### F. Small starters

1. **Review the fixes after the review of the index check.** Commits `9a5cdc5` and `32f8d81` have been tested, but nobody except
   their author has read them. Start from the [report](../research/reviews/indices/README.md).
2. `troth run` doesn't say that an index in `requires` is out of bounds. `troth prove` does.
3. `--json` prints nothing on standard output if the exit code is 2.
4. A long chain of `&&` in one clause can be too much for the search: 60 calls of a `spec fn` with 26 parts work, 120 don't. The search was changed since, which didn't help here.

### G. Specifications that explode

`if`s inside of terms, and uses of different indices, multiply obligations: ten nested calls of a `spec fn` with one `if` take 2 GB. Obligations for the
conjuncts of one formula should share what they have in common. This changes `obsOf` in `formal/Troth/SymExec.lean` and its proof. The
[review](../research/reviews/merged/README.md) has the measurements, and KNOWN_LIMITATIONS.md the cases that have to get better.

### H. A larger language

Modules, generics, strings and effects in signatures. Only the last one has a design. Each starts with one in `docs/design/`, with what
[Rattle and Blood](../research/FEATURE_MATRIX.md) do and what it costs in `formal/`, and with the owner's yes.

**Arrays of structs: done**, except for what [the design](design/ARRAYS_OF_STRUCTS.md) rules out: arrays in elements, and one as a parameter of `main`. For whoever changes them:

- **Files:** `Ty.rows`, `Elem` and `storeRow` in `Source.lean`; `Ty.evens`, `Ctx.keep`, `Exp.ofRow` and `storeAll` in `Lower.lean`; [Columns.lean](../formal/Troth/Columns.lean); `Place.part` in `types.rs`. For `permutation`, `columnRows` in `Semantics.lean`, `Lemma.form` in `Check.lean`, its copy in `crates/prover/src/checker.rs`, and `rearrange` in `search.rs`. `research/reviews/arrays_of_structs/planted.py` plants mistakes.
- **Trap:** a rule of the lowering that looks at core code can't see which array a column comes from. Look at the source expression instead.
- **Trap:** the lowering adds claims about lengths to `requires`, and nobody proves them for a function that nobody calls. `evens_hold` in `LowerSound.lean` does. A new kind of value with arrays in it needs a case there.
- **Trap:** a part of an element can be without any integer, such as an empty struct. Then no column is read or stored, and nothing would check the index.
- **Trap:** a rule about several columns has to ask for every one of them, not only for the first. In every run they are equally long, but a certificate can name any arrays.
- **Trap:** in an element with an enum, the columns of the other variants have to be 0. Whatever makes an element has to keep that (`LVal.Good` in `LowerSpec.lean`).

## Questions for the owner

Until there is an answer, do what the last column says.

| Question | Until then |
|---|---|
| The lexer and the parser exist in [Troth](../frontend/README.md) now. Should a type checker follow, in Troth or in Lean? [The design](design/FRONT_END_IN_TROTH.md#the-decision-about-the-rest) compares them | Neither |
| May `troth build` stay dependent on `rustc`? | Yes, as an experiment with a label |
| Who that knows Lean, and isn't an AI, can read `Source.lean` and `Statements.lean`? | The documents say that nobody has |
| Is Troth the final name? | It is provisional |

## When you stop

Leave a clean working tree. Update PROGRESS.md and the entry of your package here: what is done, what is left, and what you tried that didn't
work. If you stop in the middle, commit on your branch with a message that says so. The next one has only what is in the repository.
