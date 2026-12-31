# Roadmap

The long-term goal is a practical systems language, for software where correctness matters and that AI agents may write:
native code without a garbage collector, contracts, effects in signatures, fast incremental checking, and evidence that anyone can
check again. One rule stays the same throughout: anything may propose, and only a proved checker decides.

"Done" means that it runs, is tested, and is documented.

| Phase | State |
|---|---|
| 0 Research and decisions | Done for the first milestone: pinned references, analyses, decisions, threat model |
| 1 Minimal executable core | Done without recursive types and generics. A program can be in several files, which share one set of names |
| 2 Ownership and effects | Started: `&mut` parameters, defined as copy in, copy out. No ownership, moves or effects |
| 3 Verification | Contracts, obligations, certificates and termination measures work. No abstract interpretation and no solver |
| 4 Incremental | Measured, and not worth it yet. Every run checks everything again |
| 5 Native code | Started: `troth build` prints core as Rust for `rustc`. Tested, not proved |
| 6 Specification validation | Started: vacuity warnings, sample runs, mutation tests, no index out of bounds in contracts, approved contracts |
| 7 Simulation, 8 Applications, 9 Advanced guarantees, 10 Ecosystem | Not started, except termination from phase 9 |

## Next

The four points that stood here are built, since 2026-12-31. Each says what it leaves open. What comes after them [is the owner's to decide](#for-the-owner-to-decide).

1. **More in `permutation`. Done for now.** A swap is found to be one, also of structs ([decision 18](docs/decisions/0018-core-compares-tables.md)), and elements that are shifted are with a second array that only the proof reads. A merge into a new array is with an array that says where each element came from, by a new rule in the checker ([decision 20](docs/decisions/0020-permutations-by-positions.md)). Open: elements with most enums, and claims about how often a value is there.
2. **Input and output**: a verified function `step(state, input) -> (state, output)` runs in a small trusted loop, in `trothck` or natively
   ([decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md)). It reads and writes bytes and nothing else. Effects in signatures come after that, if at all ([design](docs/design/EFFECTS.md)).
3. **A held-out copy of approved contracts** that a new version still has to meet, because agents tend to weaken a
   contract that they can't prove. **Built** as `troth prove --approved` ([design](docs/design/CONTRACT_LOCK.md), [decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)). Its [reviewers](research/reviews/approved/README.md) didn't get past it, and an agent that couldn't meet a contract said so, instead of adding a `requires` ([test](research/LOG.md#26-does-an-agent-weaken-a-contract-when-nobody-watches), one run for each case).
4. **Moves** in the language, so that it is an error or at least visible where an array is copied. [The design](docs/design/MOVES.md) advises to show the copies and to leave the language as it is. That is built: `troth build` notes each copy, and `--no-copies` refuses them.
   Whether the language needs more is open until the notes show it. Native code already moves an array that nothing reads later ([decision 15](docs/decisions/0015-native-code-through-rust.md)). `&mut` arguments work for variables, fields and elements of arrays, as in
   `swap(&mut a[i], &mut a[j])`, where `i != j` is an obligation ([decision 14](docs/decisions/0014-elements-as-mutable-arguments.md)).

### What the matching engine said

[The matching engine](docs/design/MATCHING_ENGINE.md) was the first larger program that isn't a compiler: 602 lines, 1,345 obligations, and no lemma or `prove` in it. It was written to find out what
is missing. In this order:

1. **Arrays of structs. Built since then.** An order was a struct, but a list of orders had to be three arrays. So whatever moved orders did it three times, and every claim about them had three parts. The engine uses an array of orders now. It isn't
   shorter or faster, but its contracts [speak of whole orders](docs/design/ARRAYS_OF_STRUCTS.md#what-came-out-differently).
2. **Samples that satisfy `requires`. Built since then.** `troth prove` and `troth mutate` only made up arguments. A book that is sorted, with arrays of the right length, never came up, so ten functions got
   the warning that nothing may satisfy their contract, and no run killed a mutant of them. Now samples also come from [runs of the program](research/LOG.md#21-where-do-samples-come-from-that-satisfy-a-special-contract), and none has the warning.
3. **Text. Built since then.** Until 2026-12-31, this page said that a contract can't say that some digits are those of a number, because it has neither sums nor recursion. That was wrong: it can, with [an array of the values in between](docs/design/SUMS.md). The engine's contracts say now what is written for each line, byte for byte, and which lines are orders. That `step` does this for every line is only tested.
   A copy of a part of an array is a loop with an invariant every time.
4. **What a function leaves alone.** A function that adds bytes to a buffer has to promise that the length of the array stays, and each loop that calls it has to say it again. **Counted, and not worth a feature yet:** 53 of the 1,266 clauses in the programs of this repository only say how long an array is ([count](research/models/sums/clauses.py)).
5. **Parameters for contracts.** One function serves both sides of the book, and gets the range of prices as two arguments that it uses only in its contract. Three functions do that, all of them in the engine, so this can wait too.

What didn't hurt: mutable arguments for two sides of one struct, constants, `match` in contracts, and termination, where every measure was obvious. Moves would have changed nothing: `troth build --no-copies` accepts it.

### For the owner to decide

**Text as a literal, and generics.** [The proposal](docs/design/LARGER_LANGUAGE.md) advises to build the first with the next program about text, and generics when two functions differ only in a type, which none do today. Its first part, several files, is built ([decision 21](docs/decisions/0021-several-files-are-one-program.md)).

**A type checker in Lean.** 2,500 lines of Rust would go out of what has to be trusted, and 1,500 to 2,500 lines of Lean definitions would come in, which somebody has to read. The lexer and the parser exist in [Troth](frontend/README.md) as a test of the
language. [The comparison](docs/design/FRONT_END_IN_TROTH.md#the-decision-about-the-rest) advises against a type checker there.

**A step for contracts that compute**, such as a sum: `iter`. [SUMS.md](docs/design/SUMS.md) advises to wait, because an array of the values in between does it today.

Still open, and needed before anyone relies on Troth: **a person who knows Lean and is independent of the project should read the definitions** in `Source.lean` and the
statements in `Statements.lean`. [A guide](docs/READING_THE_LEAN.md) says what to read, and what each definition should say. The owner has accepted the [rules behind them](PROGRESS.md#reviews) from a summary, so the work
goes on. On 2026-12-31, the owner read the Lean text as it was then (5e9c974) and found nothing wrong. Later changes in `formal/` aren't covered by that.

[docs/HANDOFF.md](docs/HANDOFF.md) has a work package for each of these, and says how to work on them.

**No proof cache for now.** The search takes 3 to 15 % of the time of 7 of 8 examples, and checking always has to run
([measurements](docs/design/PROOF_CACHE.md)).

## Later

Bit vectors and wrapping operators, multisets in specifications, abstract interpretation to infer simple
invariants, solver proofs rebuilt as certificates, resource bounds, structured concurrency.
