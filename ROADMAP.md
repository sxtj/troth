# Roadmap

The long-term goal is a practical systems language, for software where correctness matters and that AI agents may write:
native code without a garbage collector, contracts, effects in signatures, fast incremental checking, and evidence that anyone can
check again. One rule stays the same throughout: anything may propose, and only a proved checker decides.

"Done" means that it runs, is tested, and is documented.

| Phase | State |
|---|---|
| 0 Research and decisions | Done for the first milestone: pinned references, analyses, decisions, threat model |
| 1 Minimal executable core | Done without recursive types, modules and generics |
| 2 Ownership and effects | Started: `&mut` parameters, defined as copy in, copy out. No ownership, moves or effects |
| 3 Verification | Contracts, obligations, certificates and termination measures work. No abstract interpretation and no solver |
| 4 Incremental | Measured, and not worth it yet. Every run checks everything again |
| 5 Native code | Started: `troth build` prints core as Rust for `rustc`. Tested, not proved |
| 6 Specification validation | Started: vacuity warnings, sample runs, mutation tests, no index out of bounds in contracts, approved contracts |
| 7 Simulation, 8 Applications, 9 Advanced guarantees, 10 Ecosystem | Not started, except termination from phase 9 |

## Next, in this order

1. **Samples that satisfy `requires`**, so that `troth prove` and `troth mutate` can say something about functions like those of [the matching engine](#what-the-matching-engine-said). This changes nothing that has to be trusted.
2. **More in `permutation`.** A swap is found to be one, also of structs ([decision 18](docs/decisions/0018-core-compares-tables.md)), and elements that are shifted are with a second array that only the proof reads. A merge into a new array isn't. That needs another rule in the checker ([design](docs/design/PERMUTATIONS.md)). Until 2026-12-30, this page said that a shift needs one too, which was wrong.
3. **Input and output**: a verified function `step(state, input) -> (state, output)` runs in a small trusted loop, in `trothck` or natively
   ([decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md)). It reads and writes bytes and nothing else. Effects in signatures come after that, if at all ([design](docs/design/EFFECTS.md)).
4. **A held-out copy of approved contracts** that a new version still has to meet, because agents tend to weaken a
   contract that they can't prove. **Built** as `troth prove --approved` ([design](docs/design/CONTRACT_LOCK.md), [decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)). Still open: a review, and a test with an agent that tries to get past it.
5. **Moves** in the language, so that it is an error or at least visible where an array is copied. [The design](docs/design/MOVES.md) advises to show the copies and to leave the language as it is. Native code already moves
   an array that nothing reads later ([decision 15](docs/decisions/0015-native-code-through-rust.md)). `&mut` arguments work for variables, fields and elements of arrays, as in
   `swap(&mut a[i], &mut a[j])`, where `i != j` is an obligation ([decision 14](docs/decisions/0014-elements-as-mutable-arguments.md)).

### What the matching engine said

[The matching engine](docs/design/MATCHING_ENGINE.md) was the first larger program that isn't a compiler: 602 lines, 1,345 obligations, and no lemma or `prove` in it. It was written to find out what
is missing. In this order:

1. **Arrays of structs. Built since then.** An order was a struct, but a list of orders had to be three arrays. So whatever moved orders did it three times, and every claim about them had three parts. The engine uses an array of orders now. It isn't
   shorter or faster, but its contracts [speak of whole orders](docs/design/ARRAYS_OF_STRUCTS.md#what-came-out-differently).
2. **Samples that satisfy `requires`.** `troth prove` and `troth mutate` make up random arguments. A book that is sorted, with arrays of the right length, never comes up, so all functions about the book get
   the warning that nothing may satisfy their contract, and no run kills a mutant of them. Samples could come from calls instead: what `start` and `order` return is a book. This changes only tools that nobody has to trust.
3. **Text.** Writing a number takes 30 lines, and its contract can't say that the digits are those of the number, because a contract has neither sums nor recursion. That is the main reason why nothing about the text is proved.
   A copy of a part of an array is a loop with an invariant every time.
4. **What a function leaves alone.** A function that adds bytes to a buffer has to promise that the length of the array stays, and each loop that calls it has to say it again.
5. **Parameters for contracts.** One function serves both sides of the book, and gets the range of prices as two arguments that it uses only in its contract.

What didn't hurt: mutable arguments for two sides of one struct, constants, `match` in contracts, and termination, where every measure was obvious. Moves would have changed nothing: `troth build` finds that no array has to be copied.

Also open: a **type checker in Lean**. 2,500 lines of Rust would go out of what has to be trusted, and 1,500 to 2,500 lines of Lean definitions would come in, which somebody has to read. The lexer and the parser exist in [Troth](frontend/README.md) as a test of the
language. [The comparison](docs/design/FRONT_END_IN_TROTH.md#the-decision-about-the-rest) advises against a type checker there. The owner decides.

Still open, and needed before anyone relies on Troth: **a person who knows Lean should read the definitions** in `Source.lean` and the
statements in `Statements.lean`. The owner has accepted the [rules behind them](PROGRESS.md#reviews) from a summary, so the work
goes on, but only AI agents have reviewed the Lean text.

[docs/HANDOFF.md](docs/HANDOFF.md) has a work package for each of these, and says how to work on them.

**No proof cache for now.** The search takes 3 to 15 % of the time of 7 of 8 examples, and checking always has to run
([measurements](docs/design/PROOF_CACHE.md)).

## Later

Obligations for the conjuncts of one formula that don't repeat each other, against the blowup of `if`s in terms
([review](research/reviews/merged/README.md)). Bit vectors and wrapping operators, multisets in specifications, abstract interpretation to infer simple
invariants, solver proofs rebuilt as certificates, resource bounds, structured concurrency.
