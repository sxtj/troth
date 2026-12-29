# Known limitations

## Language

- No references, borrowing, moves, enums, `match`, generics, modules, closures, effects, error handling, strings,
  floating point or concurrency. Arrays hold only integers and booleans, and assigning one copies it.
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
- Obligations grow with the program and not with its paths, but the search for one proof can still need a case for
  every path. It finds bounds for integers and array lengths across `if`s in a row by itself, but not across long
  `else if` chains in a row, and not for array elements: a claim about all elements after eight `if`s that each
  change one isn't found. A `prove` after each `if` that says what holds so far makes both easy again
  ([BENCHMARKS.md](BENCHMARKS.md)). The search also gives up after very large `if`s: 400 calls in one
  branch work and 500 don't, a chain of 100 `else if`s works and one of 190 doesn't.
- Time and memory grow with about the fourth power of the length of an array literal: 100 elements take a second, 200
  take 12 seconds and 500 MB. `[x; n]` doesn't have this problem.
- What `prove` and invariants say isn't covered by a theorem about the source ([SOUNDNESS.md](SOUNDNESS.md)).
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
- If `prove --evidence` is interrupted while it writes, the next run asks to move the files away.
- With exit code 2, `--json` prints nothing on standard output, only a message on standard error.
- `troth` stops `trothck` when it uses more than 4 GB. That limit is fixed, and is measured five times a second.
- Killing `troth` can leave a running `trothck`, which nothing limits then, and a folder in the temporary directory behind.
- Developed on macOS on Apple Silicon. On Linux, only the tests have been run. Windows hasn't been tried.
