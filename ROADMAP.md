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
| 6 Specification validation | Started: vacuity warnings, sample runs, mutation tests, no index out of bounds in contracts |
| 7 Simulation, 8 Applications, 9 Advanced guarantees, 10 Ecosystem | Not started, except termination from phase 9 |

## Next, in this order

1. **Moves** in the language, so that it is an error or at least visible where an array is copied. This has no design yet. Native code already moves
   an array that nothing reads later ([decision 15](docs/decisions/0015-native-code-through-rust.md)). `&mut` arguments work for variables, fields and elements of arrays, as in
   `swap(&mut a[i], &mut a[j])`, where `i != j` is an obligation ([decision 14](docs/decisions/0014-elements-as-mutable-arguments.md)).
2. **Input and output**: a verified function `step(state, input) -> (state, output)` runs in a small trusted loop, in `trothck` or natively
   ([decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md)). It reads and writes bytes and nothing else. Effects in signatures come after that, if at all ([design](docs/design/EFFECTS.md)).
3. **A held-out copy of approved contracts** that `prove` compares with, because agents tend to weaken a
   contract that they can't prove.
4. **The matching engine** as the first larger program. It should decide the order of what follows.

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
