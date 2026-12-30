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
- Arrays are shared until someone changes them. The printer goes backwards through a function to see which arrays are read later. Those that
  aren't are moved, so `a = f(a)`, which is what a `&mut` argument is in core, copies nothing. If the printer gets that
  wrong, `rustc` refuses the program, because safe Rust can't use a value after it was moved.
- The text has `#![forbid(unsafe_code)]`. Variables and functions have numbers in it. Names from the source are in it only as
  escaped strings, to print results.
- **Out of memory or stack** is an outcome of its own, with exit code 3, and never a result. A program counts what its arrays take, up to
  `TROTH_MEMORY_MB` (4096 unless set), and looks at the stack at the start of each function. Asking the system isn't enough, because macOS and
  Linux promise more memory than there is.
- `requires` of `main` can't be checked in the native program, since nothing evaluates formulas there, so a `main` that has one is
  an error (`native-requires`).

**Trusted in addition**, for the program that comes out, not for the verdict: the printer (`native.rs`), the runtime
(`native_runtime.rs`), `rustc` with LLVM and the standard library, and the linker.

**Given up.** `rustc` 1.88 or newer has to be installed, and takes most of a second for a small program. `Rc` counts owners at run time.

**Alternatives.** `i128` for everything would be simpler, and slower. `Vec` with a copy at each assignment is what the interpreters do. Real
pointers for `&mut` need a proof that they do the same as copies ([decision 12](0012-mutable-parameters.md)). Moving
values needs none, because core only has values.

**Revisit** if Troth has to run without `rustc`, if somebody proves a back end, or if a check that was proved is to be left out.
