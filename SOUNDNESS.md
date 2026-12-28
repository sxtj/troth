# Soundness

What is proved, what is only tested, and what is assumed. `formal/audit.sh` rebuilds every proof and fails if one
is unfinished or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`.

## The theorems

All are in `formal/Troth/` and are about the **core** program that `trothck` read.

- **`verified_sound`** (`Check.lean`). If `P.check certs = true`, `f` is a function of `P`, and the arguments have
  the parameters' types and satisfy `req`, then after any number of steps the run isn't at a fault, and if it is
  done, the results have the right types and satisfy `ens`. This is partial correctness.
- **`verified_total`** (`Check.lean`). If also `f` has a measure (`dec`), then there is a number of steps after which
  the run is done, with results that have the right types and satisfy `ens`.
- **`type_safety`** (`Typing.lean`). A well-typed program never reaches the fault `stuck`, and its results have the
  declared types. This needs no contracts and no certificates.
- **`erasure`** (`Erasure.lean`). A program without its ghost statements, invariants, measures and contracts takes
  the same steps to the same results and faults.
- **`Cert.check_sound`**, **`Ob.check_sound`** (`Check.lean`). An accepted certificate means that the obligation is
  true for all values.
- **`Fn.obs_sound`** (`SymExec.lean`). If the obligations of a function are true, its body meets its contract.

`P.check` is the function that `trothck check` calls, and its result decides the exit code.

## What the theorems don't say

- Nothing about the **source** program directly. They are about the core program that the compiler printed.
- Nothing about running out of memory or stack, time, or information leaks.
- Nothing about whether a contract says what its author meant.
- For a function that is reported as `partial`, nothing about termination.
- The theorems are about the **whole** program. If the program is rejected, `prove` still reports which functions
  have all their obligations and callees accepted. That is a sound reading of the method (a function depends only
  on contracts of its callees), but no Lean theorem states it for a part of a program.

## Trusted

1. Lean's kernel for the proofs, and Lean's compiler and runtime for the binary `trothck`. The runtime uses GMP
   for large integers.
2. `formal/Main.lean`: reading core text and certificates, and the exit code.
3. `crates/troth`: lexer, parser, type checker and lowering, and the way results are reported.
4. `crates/core/src/sexpr.rs`: printing core text.
5. The operating system and the hardware.

`crates/prover` isn't trusted.

## Tested, not proved

See [PROGRESS.md](PROGRESS.md) for the latest results.
