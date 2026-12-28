# Progress

State after the first milestone, 2026-12-28. What is next: [ROADMAP.md](ROADMAP.md). Times: [BENCHMARKS.md](BENCHMARKS.md).

## What runs

`troth` parses and type checks a program, runs it, lowers it to the core language, searches for proofs of its
contracts, and has `trothck` check them. `trothck` is compiled from the Lean code that the soundness theorem is
about. All seven programs in [examples/](examples) verify, with termination: 363 obligations.

- **Language**: integers of 8 to 64 bits, `bool`, structs, tuples, arrays with creation and update, functions,
  loops, recursion, early return, `assert`.
- **Contracts**: `requires`, `ensures`, `invariant`, `decreases`, `prove`, `spec fn`, `old`, bounded `forall` and
  `exists`, `permutation`.
- **Commands**: `check`, `core`, `run`, `prove` (with JSON and exported evidence), `mutate`.

## What is proved

See [SOUNDNESS.md](SOUNDNESS.md) for the statements and what they leave out. In short: if `trothck` accepts a core
program, no run that satisfies `requires` faults, results satisfy `ensures`, and functions with a measure
return. Type safety and the erasure of ghost code are proved too. `formal/audit.sh`: ok, with only `propext`,
`Classical.choice` and `Quot.sound`.

The step from source to core isn't proved. The next section is all there is for it.

## What is tested

| Test | Result |
|---|---|
| `cargo test` | 57 tests pass, 1 is skipped because it only prints times |
| Programs that must be rejected, with their error codes | 143 of 143 |
| Runs with a known result (`// run:` lines) | 165 of 165 |
| Examples with a wrong contract or a broken implementation | 24 of 24 rejected |
| Source interpreter against the Lean semantics of the lowered program, 60,000 random programs | no difference |
| Seeded bugs in the lowering and the interpreter | 25 of 26 found by the random programs. The other, in `old(p)`, now has tests of its own |
| Search against brute force on small values | proved nothing invalid |
| Rust certificate check against the one in Lean, about 105,000 certificates | they agree, except for one harmless case below |
| Broken, missing or lying `trothck`, 10 kinds | never reported as verified |

The random programs run with 1,500 seeds in `cargo test`. The larger numbers are from single longer runs.

**Do the contracts say enough?** `troth mutate` changes one thing at a time in the examples:

| Mutants | Killed by a run | Still meet the contract | Unknown |
|---|---|---|---|
| 306 | 233 | 39 | 34 |

Of the 39, 21 change the test data in the `main` of `sort`, whose contract is weak on purpose. The rest are mostly
equivalent to the original, such as `<` for `<=` between equal values. "Unknown" is mostly loops that never end.
An example of what this is for: the first contract of `sort` asked only for a sorted result. A sort that
overwrites an element instead of swapping met it. `permutation(result, old(a))` rules that out.

## Independent reviews

**The Lean core and `trothck`**, by an agent that wrote none of it. No soundness bug: 540,000 random programs, of which
87,000 were accepted, with 1.65 million runs and no contradiction; 21 programs written to misbehave, with thousands of
hostile certificates each; and the proofs passed `leanchecker` and the independent checker `nanoda`. To see whether
the fuzzer would notice a bug, the reviewer planted 14 in copies of the checker: 13 were found, one (a `fill` that
reuses a logical variable) was not, so for that rule only the proof counts. What the review did find, all fixed:

- `audit.sh` accepted a theorem that never reached Lean's kernel, and nothing fixed what the theorems say. Now
  `leanchecker` runs on every module, and `formal/Statements.lean` repeats the statements. `formal/audit_test.sh`
  plants three faults.
- Core formulas could use an array as an integer, which counts as 0, so a contract could say nothing. `trothck` now
  rejects them. The front end never produced any.
- Three wrong statements in CORE.md, and numbers such as `1_000` in core text.

**The front end and the lowering**, by the same agent, which wrote none of this either. It wrote its own
generator and evaluators in Python from LANGUAGE_SPEC.md, so that errors of the parser and the type checker, which our
two interpreters share, would show. On 27,073 random programs with 1.3 million runs, results, faults and the value of every
contract clause agreed. No false one of 348 hand-written claims was accepted. Of 17 bugs planted in a copy, 14 were found
at once, one only after the generator was extended, and two showed up only as compile errors or a crash. The review found
no bug in the lowering or the type checker. It did find these, all fixed with a regression test first:

- **A lone carriage return didn't end a comment.** An editor may show an `ensures` clause on its own line where the
  compiler sees only a comment, and the program was reported as verified without it. Such characters are now errors.
- **A `decreases` that nothing checked was dropped silently**, and the function was reported as `partial`. Now it is an error.
- The source could send control codes to the terminal through error messages, and so hide a verdict.
- `--evidence` left the files of an earlier program in place when the new one failed, could name the wrong checker,
  and didn't say when a contract is empty.
- An empty program counted as verified, and `mutate` tested contracts against functions that broke them.

## Known bugs and gaps

- The Rust copy of the certificate check rejects a few certificates that Lean accepts, for products above the size
  limit. This can lose a proof, not make a false one.
- See [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md) for what is missing on purpose.

## Soundness bugs so far

None in the Lean checker. One in the front end: the carriage return above, where the program that was verified
wasn't the one that a reader could see. Tests: `tests/negative/control_*.troth`.
