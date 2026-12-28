# Soundness

What is proved, what is only tested, and what is assumed. `formal/audit.sh` builds everything from scratch, gives all
declarations to Lean's kernel a second time, and fails if a proof is unfinished, uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, or if a headline theorem doesn't say what `formal/Statements.lean`
says. It also refuses metaprogramming in `formal/`, and compares `trothck` with what the sources give.
`formal/audit_test.sh` plants seven such faults and checks that the audit finds them. The audit is a guard against
mistakes. A change to `formal/` still needs a reader, above all one to the definitions that the theorems use.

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
- The theorems are about a whole program. If a program is rejected, `prove` makes a smaller one from the functions
  whose own obligations and callees are fine, and has `trothck` check that. `proved` for a single function means
  that this smaller program was accepted.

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
