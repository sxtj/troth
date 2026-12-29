# Roadmap

The long-term goal is a practical systems language, for software where correctness matters and that AI agents may write:
native code without a garbage collector, contracts, effects in signatures, fast incremental checking, and evidence that anyone can
check again. One rule stays the same throughout: anything may propose, and only a proved checker decides.

"Done" means that it runs, is tested, and is documented.

| Phase | State |
|---|---|
| 0 Research and decisions | Done for the first milestone: pinned references, analyses, decisions, threat model |
| 1 Minimal executable core | Done without algebraic data types, `match`, modules and generics |
| 2 Ownership and effects | Not started. Everything is a value, so there is no aliasing yet |
| 3 Verification | Contracts, obligations, certificates and termination measures work. No abstract interpretation and no solver |
| 4 Incremental | Not started. Every run checks everything again |
| 5 Native code | Not started. Programs are interpreted |
| 6 Specification validation | Started: vacuity warnings, sample runs, mutation tests |
| 7 Simulation, 8 Applications, 9 Advanced guarantees, 10 Ecosystem | Not started, except termination from phase 9 |

## Next, in this order

1. **Enums and `match`**, by flattening to a tag and fields as structs are now. Settle first what a constant's name
   in a pattern means, since it silently binds in both reference languages.
2. **`&mut` parameters as value in, value out.** Accept a borrow only when its translation to the value semantics is
   proved. Then moves, so that arrays aren't copied.
3. **Effects**: a finite set, `needs` and `fails`, checked by the core type checker, with a proof that a trace
   uses only declared effects.
4. **A proof cache** keyed by the tree of the function and the contracts that it uses. `trothck` rechecks the
   certificates, so a stale entry can cost time but not soundness.
5. **Native code** through Cranelift, tested against both interpreters, with all checks kept.
6. **Join points** after an `if` in the obligation generator, before programs get large: today the code after it is
   walked once per branch. The rule needs its own proof (`vogels2010vcg`, `flanagan2001compact`).
7. **A held-out copy of approved contracts** that `prove` compares with, because agents tend to weaken a
   contract that they can't prove.
8. **The matching engine** as the first larger program. It should decide the order of what follows.

## Later

A meaning for `prove` and invariants in `Source.lean`, for example a run mode in which a false one is a fault, with a
theorem that a verified program never has one.

Bit vectors and wrapping operators, multisets in specifications, abstract interpretation to infer simple
invariants, solver proofs rebuilt as certificates, resource bounds, structured concurrency.
