# Soundness

What is proved, what is only tested, and what is assumed. `formal/audit.sh` builds everything from scratch, gives all
declarations to Lean's kernel a second time, and fails if a proof is unfinished, uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, or if a headline theorem doesn't say what `formal/Statements.lean`
says. It also refuses imports from outside `formal/`, commands such as `#eval`, and a list of words that
metaprogramming needs, and compares `trothck` with what the sources give.
`formal/audit_test.sh` plants nine such faults and checks that the audit finds them. The audit is a guard against
mistakes. A change to `formal/` still needs a reader, above all one to the definitions that the theorems use.

## The theorems

All are in `formal/Troth/`. The first four are about the **source tree** that `trothck` read
([SOURCE.md](docs/specification/SOURCE.md)), and about the meaning that `Source.lean` gives it.

- **`Src.source_sound`** (`LowerSound.lean`). If `S.check certs = true`, `f` is a function of `S`, and the arguments have
  the parameters' types and satisfy `requires`, then no run of `f` ends in a fault, whatever its fuel, and if it
  returns, the result has the right type and satisfies `ensures`. This is partial correctness.
- **`Src.source_total`** (`LowerSound.lean`). If also `f` has a measure (`dec`), then with enough fuel the run returns,
  with a result that has the right type and satisfies `ensures`.
- **`Src.runFn_mono`** (`Fuel.lean`). A run that returned or faulted does the same with more fuel. So fuel only decides
  whether a run finishes, and can't hide a fault.
- **`Src.source_run`** (`LowerSound.lean`). If the lowered program type checks, every run of a source function has the
  same outcome in core: the same result, the same fault, or no end so far. This holds for programs that nobody has
  verified, and it is why `trothck run` may run the core program. The values of `requires` and `ensures` that it prints
  are those of the source by `Fn.pre_core` and `Fn.post_core`, which `source_sound` uses.

The others are about **core**, and the first three rest on them.

- **`verified_sound`**, **`verified_total`** (`Check.lean`). What `source_sound` and `source_total` say, for a core program
  and its steps.
- **`type_safety`** (`Typing.lean`). A well-typed program never reaches the fault `stuck`, and its results have the
  declared types. This needs no contracts and no certificates.
- **`erasure`** (`Erasure.lean`). A program without its ghost statements, invariants, measures and contracts takes
  the same steps to the same results and faults.
- **`Cert.check_sound`**, **`Ob.check_sound`** (`Check.lean`). An accepted certificate means that the obligation is
  true for all values.
- **`Fn.obs_sound`** (`SymExec.lean`). If the obligations of a function are true, its body meets its contract.

`S.check` is the function that `trothck check` calls, and its result decides the exit code. It lowers `S`, type checks
the core program, computes the obligations and checks the certificates.

## What the theorems don't say

- Nothing about what **`prove`, `invariant` and `decreases`** say in the source. Running a program ignores them, and
  the theorems compare only `requires` and `ensures` with the source. If the lowering made every `prove` true, all
  theorems would still hold, and `prove x == 7` would be accepted. A wrong invariant can't make a contract or
  termination count as proved when it isn't, but "the invariant holds" and "this `prove` is true" are only tested.
- Nothing directly about a call meeting the `requires` of the function that it calls. The checker demands it, and
  what follows from it, no faults and a true `ensures`, is proved.

- Nothing about the **text** of a program directly. They are about the source tree that the compiler printed for it.
- Nothing about running out of memory or stack, time, or information leaks.
- Nothing about whether a contract says what its author meant.
- For a function that is reported as `partial`, nothing about termination.
- The theorems are about a whole program. If a program is rejected, `prove` makes a smaller one from the functions
  whose own obligations and callees are fine, and has `trothck` check that. `proved` for a single function means
  that this smaller program was accepted.

## Trusted

1. Lean's kernel for the proofs, and Lean's compiler and runtime for the binary `trothck`. The runtime uses GMP
   for large integers.
2. `formal/Main.lean`: reading source trees, and the exit code.
3. `formal/Troth/Source.lean`: that it defines what a Troth program is meant to do.
4. `crates/troth`: lexer, parser, type checker, the step to the source tree (`tree.rs`), and the way results are
   reported.
5. `crates/core/src/source.rs`: printing source trees.
6. The operating system and the hardware.

`crates/prover` isn't trusted.

## Tested, not proved

See [PROGRESS.md](PROGRESS.md) for the latest results.
