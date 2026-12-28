# Known limitations

## Language

- No references, borrowing, moves, enums, `match`, generics, modules, closures, effects, error handling, strings,
  floating point or concurrency. Arrays hold only integers and booleans, and assigning one copies it.
- No native code. Both interpreters are for reference, not speed.
- No wrapping or saturating operators, shifts or bitwise operators.

## Verification

- **The step from source to core isn't proved**, only tested. The theorems are about the core program.
- Running out of memory or stack is outside every theorem. A "total" function returns after finitely many steps of
  the semantics, which has unlimited memory and stack.
- For a function reported as `partial`, "verified" doesn't mean that it returns.
- The theorems are about a program that is accepted as a whole. `proved` for one function of a rejected program
  follows from how the method works, but no theorem states it.
- In a specification, `a[i]` out of bounds is 0. A clause without a guard can be true for the wrong reason.
- Arithmetic proofs are mostly linear. Products are multiplied out, but a proof that needs a new product may need a
  `prove` step. Specifications can divide only by a literal above zero.
- Specifications have no sequences, sets, multisets or recursive definitions, so "is a permutation" can't be written.
- The code after an `if` is walked once per branch, so obligations double with each `if` in a row
  ([BENCHMARKS.md](BENCHMARKS.md)).
- Loop invariants and measures must be written by hand.
- Nothing is cached. Every `prove` starts again.

## Tools

- Sample runs and mutation tests use a few hundred small inputs per function. Finding nothing means little.
- A mutant that loops forever is "unknown", because a run can't show that it never ends.
- A mutant that still meets its contract may be equivalent to the original. Someone has to look.
- Messages show a value that no variable holds any more, such as one from before an assignment, as `?7`.
- The evidence manifest isn't signed.
- Only macOS on Apple Silicon has been tried.
