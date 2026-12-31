# 15. Native code: core printed as safe Rust

**Decision.** `troth build FILE PROGRAM` proves the program as `troth prove` does, and stops if that fails. Then it takes the core
program from `trothck core`, prints it as safe Rust and has `rustc` compile that. This is an experiment: that the result does the same as the
source is tested, not proved, and the command says so each time, with the version of `rustc`.

**Why.** The way from the source tree to core is proved, so a back end that starts at core has to be right about 12 statements
and 12 kinds of expressions only. Rust gives them a defined meaning, also for overflow and wrong indices, frees memory without a garbage
collector, and needs no new dependency. [NATIVE_CODE.md](../design/NATIVE_CODE.md) compares the alternatives.

**How.**

- All range, bounds and division checks and all `assert`s stay, although they can't fail in a verified program. A mistake in the
  back end is more likely to stop the program than to give a wrong result.
- Each operation is computed in the first of `i64`, `u64` and `i128` that has room for the ranges of its operands and of its result. An array
  has the smallest type that fits for its elements.
- The printer goes backwards through a function to see which arrays are read later. Those that aren't are moved, so `a = f(a)`, which is what a
  `&mut` argument is in core, copies nothing, also in a loop. An array that is only looked at is dropped right after the last statement that does, so it
  takes no more memory, and no other owner has to copy it for a change. Where nothing after it takes memory or changes an array, it stays until the function returns, because `rustc` takes
  minutes for functions with thousands of such `drop`s.
- A parameter that a function never changes, returns, gives to a variable that it changes, or passes to a function that does is a reference. The caller keeps the array until the call
  returns. So there are two exceptions, for a caller that doesn't need the array any more: a function that can call the caller again gets the array, because
  otherwise recursion would keep one for each level, and so does one that changes another array in the same call that may be the same. Other callers that still need the array then have to share it.
- An array that is never copied anywhere has one owner and is a plain `Vec` (`Arr` in the runtime). If a program has to copy one, as for `let b = a` when both are read later, then all variables, parameters and
  results that can hold this array are `Shared`: a copy only counts one more owner, and the elements are copied when one of several owners changes them. The printer
  decides this for the whole program, before it runs, so an array that is never copied costs nothing extra.
- A copy that only a proof reads isn't made, such as `let before = a;` for a later `prove`.
- `x = y` for two arrays is made as late as possible, and until then `y` is read instead (`sink.rs`). The lowering puts an argument in a variable if a call comes after it, so before that, `f(a, g(a))` copied `a` for nothing.
- `troth build` prints a note for each place that still copies an array, and `--no-copies` makes it an error ([MOVES.md](../design/MOVES.md#step-1-notes)).
- If the printer gets moves or references wrong, `rustc` refuses the program, because safe Rust can't use a value after it was moved or
  change one that is borrowed. A copy too many, or an array that stays too long, isn't noticed that way. The tests have programs that would copy or keep terabytes.
  Nor does `rustc` notice if `sink.rs` moves an assignment past a change, or if `unread.rs` leaves out what is needed. The program would compute something else, and only the tests stand in the way.
- The text has `#![forbid(unsafe_code)]`. Variables and functions have numbers in it. Names from the source are in it only as
  escaped strings, to print results.
- **Out of memory or stack** is an outcome of its own, with exit code 3, and never a result. A program counts what its arrays take, up to
  `TROTH_MEMORY_MB` (4096 unless set), and looks at the stack at the start of each function that calls another one. Asking the system isn't enough, because macOS and
  Linux promise more memory than there is.
- `rustc` writes into a temporary folder, and the finished program is moved to its name in one step. It has no symbols, and folders of the
  computer that built it aren't named in it.
- `requires` of `main` can't be checked in the native program, since nothing evaluates formulas there, so a `main` that has one is
  an error (`native-requires`).

**Trusted in addition**, for the program that comes out, not for the verdict: the text of core that `trothck core` prints, whose lowering is proved
but not its printing, the reader for it (`sexpr.rs`), the printer (`native.rs`, `unread.rs`, `sink.rs`), the runtime (`native_runtime.rs`), `rustc` with LLVM and
the standard library, and the linker. `trothck check` never sees that text.

**Given up.** `rustc` 1.88 or newer has to be installed, and takes about 0.3 s for a small program. With hundreds of arrays in one function it takes minutes. One copy
makes an array slower everywhere that it goes: the sort of the benchmarks takes 0.69 s instead of 0.07 s if its `main` keeps the array from before, and the first change after a copy still takes time for all elements.

**Alternatives.** `i128` for everything would be simpler, and slower. `Vec` with a copy at each assignment is what the interpreters do. Sharing with `Rc` until somebody changes
an array was the first version, for all arrays. Each access asked for the number of owners, and a sort took ten times as long as in Rust ([times](../../BENCHMARKS.md#native-code)). A `Vec` that
becomes an `Rc` when it is shared, decided while the program runs, took half the time of the first version. `Vec` for everything, with a copy at once, was the second version. It made some verified
programs quadratic, and one ran out of memory ([review](../../research/reviews/arrays/README.md)). Real
pointers for `&mut` need a proof that they do the same as copies ([decision 12](0012-mutable-parameters.md)). Moving
values needs none, because core only has values.

**Revisit** if Troth has to run without `rustc`, if somebody proves a back end, or if a check that was proved is to be left out.
