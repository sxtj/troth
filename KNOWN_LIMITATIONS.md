# Known limitations

## Language

- No references, borrowing, moves, recursive types, generics, modules, closures, effects, error handling, strings,
  floating point or concurrency. Arrays hold only integers and booleans, and assigning one copies it.
- Patterns can't be nested, and enums can't be compared with `==` in code. Use `match`.
- No native code. Both interpreters are for reference, not speed.
- No wrapping or saturating operators, shifts or bitwise operators.

## Verification

- **The front end isn't proved**, only tested. The theorems are about the typed source tree that it prints.
- Running out of memory or stack is outside every theorem. A "total" function returns after finitely many steps of
  the semantics, which has unlimited memory and stack.
- For a function reported as `partial`, "verified" doesn't mean that it returns.
- In a specification, `a[i]` out of bounds is 0. A clause without a guard can be true for the wrong reason.
- Arithmetic proofs are linear after products are multiplied out. Something like `2*a*b <= a*a + b*b` isn't found.
  Specifications can divide only by a literal above zero.
- Specifications have no sequences, sets, multisets or recursive definitions. `permutation(a, b)` is built in,
  and proved for swaps. A sort that shifts elements, or a rotation, isn't proved to be one.
- A goal that can't be proved may take a second or more before the search gives up.
- The code after an `if` is walked once per branch, so obligations double with each `if` in a row
  ([BENCHMARKS.md](BENCHMARKS.md)). A `match` has the same problem with each of its arms: if a function and its
  contract both `match` on an enum with 40 variants, there are 1,600 obligations.
- Loop invariants and measures must be written by hand.
- Nothing is cached. Every `prove` starts again.

## Tools

- Sample runs and mutation tests use a few hundred small inputs per function. Finding nothing means little.
- Both interpreters give up on a single array with more than 10,000 elements. Many smaller arrays can still use a
  lot of memory.
- A mutant that loops forever is "unknown", because a run can't show that it never ends.
- A mutant that still meets its contract may be equivalent to the original. Someone has to look.
- Messages show a value that no variable holds any more, such as one from before an assignment, as `?7`.
- The evidence manifest isn't signed.
- Killing `troth` can leave a running `trothck` and a folder in the temporary directory behind.
- Only macOS on Apple Silicon has been tried.
