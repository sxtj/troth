# Soundness

What is proved, what is only tested, and what is assumed. `formal/audit.sh` builds everything from scratch, gives all
declarations to Lean's kernel a second time, and fails if a proof is unfinished, uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, or if a headline theorem doesn't say what `formal/Statements.lean`
says. It also refuses imports from outside `formal/`, commands such as `#eval`, and a list of words that
metaprogramming needs, and compares `trothck` with what the sources give.
`formal/audit_test.sh` plants thirteen such faults and checks that the audit finds them. The audit is a guard against
mistakes. A change to `formal/` still needs a reader, above all one to the definitions that the theorems use.
[docs/READING_THE_LEAN.md](docs/READING_THE_LEAN.md) says which these are, and what each should say.

## The theorems

All are in `formal/Troth/`. The first nine are about the **source tree** that `trothck` read
([SOURCE.md](docs/specification/SOURCE.md)), and about the meaning that `Source.lean` gives it.

- **`Src.source_sound`** (`LowerSound.lean`). If `S.check certs = true`, `f` is a function of `S`, and the arguments have
  the parameters' types and satisfy `requires`, then no run of `f` ends in a fault, whatever its fuel, and if it
  returns, the result and the final values of the `&mut` parameters have the right types and satisfy `ensures`. This is
  partial correctness.
- **`Src.source_claims`** (`LowerSound.lean`). The contracts inside of functions are true. An *audited* run
  (`runWith true` in `Source.lean`) also evaluates every contract that it comes to, and ends as `broken` at the first one
  that is false: the types of the arguments and `requires` when a function is called, the types of the result and the final
  values and `ensures` when it returns, every `prove`, and the invariant of a loop whenever the loop is about to evaluate
  its condition. Under the assumptions of `source_sound`, no audited run is `broken`, and it does what the program does.
  This includes programs that never end, for as far as they run. `Statements.lean` has small programs whose audited runs
  are `broken`, so the theorem isn't empty.
- **`Src.source_total`** (`LowerSound.lean`). If also `f` has a measure (`dec`), then with enough fuel the run returns,
  with a result and final values that have the right types and satisfy `ensures`.
- **`Src.runFn_mono`** (`Fuel.lean`). A run that returned or faulted does the same with more fuel. So fuel only decides
  whether a run finishes, and can't hide a fault.
- **`Src.source_run`** (`LowerSound.lean`). If the lowered program type checks, every run of a source function has the
  same outcome in core: the same result and final values, the same fault, or no end so far. Results and final values have their
  types, so they are determined by what core returns, and no run ends in the fault `stuck`. This holds for programs that nobody has
  verified, and it is why `trothck run` may run the core program. The values of `requires` and `ensures` that it prints
  are those of the source by `Fn.pre_core` and `Fn.post_core`, which `source_sound` uses.
- **`Src.serve_sound`** (`Serve.lean`). `serve` is a loop that calls a function `step(state, input) -> (state, output)` once
  for each input in a list. Before each call it checks the types and evaluates `requires`, and it stops if that fails. If
  `S.check certs = true` and `step` has the right shape (`Fn.stepShape`, which excludes `&mut` parameters), then the contract of
  `step` allows every output, call by call, for some states in between. No call faults or returns
  something else than a state and an output. If the loop finishes, there is one output for each input.
- **`Src.serve_exact`** (`Serve.lean`). For the same programs, what the loop does exactly: the outputs are those of the calls in the order of the inputs, each in
  the state that the call before returned, and the loop refuses an input only if the types or `requires` are false for it and the state that was reached.
- **`Src.serve_total`** (`Serve.lean`). If also `step` has a measure, then with enough fuel no call runs out of it. With the two theorems above, the
  loop gets through every finite list of inputs, or up to the first one that it refuses. For a `partial` step, nothing says so.
- **`Src.linked_enough`** (`Link.lean`). If the checker accepts a program with two more functions, one that calls `step` after `start` and one that calls `step` after
  `step`, each with any input, then `serve` on this program never refuses a call, for any list of inputs that are bytes. It assumes that `requires` of `step` names no variables but its two
  parameters (`Spec.within`). `troth build` makes these functions for native programs, which can't evaluate `requires`.

The others are about **core**, and the first three above rest on them.

- **`verified_sound`**, **`verified_claims`**, **`verified_total`** (`Check.lean`). What `source_sound`, `source_claims`
  and `source_total` say, for a core program and its steps. `verified_claims` says less than `source_claims`: it covers `prove`,
  invariants, and the types and `requires` of a call, but not the types and `ensures` of what a call returns.
- **`type_safety`** (`Typing.lean`). A well-typed program never reaches the fault `stuck`, and its results have the
  declared types. This needs no contracts and no certificates.
- **`erasure`** (`Erasure.lean`). A program without its ghost statements, invariants, measures and contracts takes
  the same steps to the same results and faults.
- **`Cert.check_sound`**, **`Ob.check_sound`** (`Check.lean`). An accepted certificate means that the obligation is
  true for all values.
- **`Fn.obs_sound`** (`SymExec.lean`). If the obligations of a function are true, its body meets its contract.

**Arrays of structs** are lists of structs in `Source.lean`, and one array for each field in core. The lowering adds the claim that these arrays are equally
long. In `ensures`, invariants and `prove`, that is one more thing to prove for each program. In `requires` it isn't, for a function that nobody calls, and a wrong claim there would make
false contracts pass. So it is proved: `Fn.pre_core` (`LowerSound.lean`, with `evens_hold`) says that whenever the arguments have their types and satisfy the `requires` of
the source, they satisfy that of core, with these claims in it. `source_sound` rests on that.

A `permutation` of two such arrays is about whole structs in `Source.lean`, and in core about the rows of two lists of columns (`columnRows` in `Semantics.lean`). `cols_perm` (`Columns.lean`) proves that these are the same. An enum in an element has zeros in the columns of the variants
that it isn't, also in every array that a run makes (`LVal.Good`). Without that, two equal arrays could have different columns.

`S.check` is the function that `trothck check` calls, and its result decides the exit code. It lowers `S`, type checks
the core program, computes the obligations and checks the certificates.

## What the theorems don't say

- Nothing about the numbers that **`decreases`** names. That the function returns is proved. That this measure goes down
  each time is what the checker demands on the way, and it says so about core, not about the source.
- A contract that no run comes to can say anything: a `prove` in a branch that is never taken, or after a call or a loop
  that never ends. So `verified` for a function that is reported as `partial` may mean only that it never returns.
- Nothing about **passing by reference**. In `Source.lean`, a call copies its `&mut` arguments in and copies them out when it
  returns. That a pointer to the variable or element of the caller would do the same, because the places of a call don't overlap, is
  tested: `interp.rs` passes references, and the differential test compares it with `trothck`. Native code
  doesn't pass pointers. It moves values, as core does.
- Nothing about **real input and output**. `serve` is a function on lists. `trothck serve` calls the same `serveOne` for each piece of its input, but the loop
  around it is trusted, and so is the part of `troth` that passes bytes on: that they are the right ones in the right order, that the state is kept, and that
  the output is written. "Written" means that the operating system was asked to and reported no error.
- Nothing about the **native program** that runs in a loop. `linked_enough` is about `serve` and a program that has the two extra functions. The one that is built doesn't have them. They
  come last and nobody calls them, so the others do the same, but that isn't proved. Neither is that `step.rs` makes the two functions that the theorem names, nor that `requires` names only parameters. The
  lowering refuses a program where it names something else (`Spec.lower` finds only the parameters in `Fn.scope`), which was read and not proved, and nothing checks it by itself.
- Nothing about whether `troth serve` gets to the end. It may stop at any call because `requires` is false for the state that `step` returned.
- Nothing about **all outputs together**. `serve_sound` relates the outputs only through the state. A claim about their sum holds only if
  the state carries the sum and the contract says so.
- Nothing about **native code**. `troth build` prints core as Rust, and `rustc` compiles it. That this does the same is tested
  ([decision 15](docs/decisions/0015-native-code-through-rust.md)).
- Nothing about the **text** of a program directly. They are about the source tree that the compiler printed for it.
- Nothing about running out of memory or stack, time, or information leaks.
- Nothing about **approved contracts** as such. With `--approved`, the theorems hold for the functions that `troth` adds, which have the approved contracts and only call those of the program. That the program's functions therefore meet these contracts is a short
  conclusion that was made by hand. That the added functions are the right ones, and that types and functions are still there, is tested ([decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)).
- Nothing about whether a contract says what its author meant. One trap is closed by the front end, which is tested and not
  proved: in the tree, an index out of bounds is 0, and the front end adds the condition that there is none. A mistake
  there could miss such an index, but not make a false claim about the tree pass
  ([decision 13](docs/decisions/0013-indices-in-contracts.md)).
- For a function that is reported as `partial`, nothing about termination.
- The theorems are about a whole program. If a program is rejected, `prove` makes a smaller one from the functions
  whose own obligations and callees are fine, and has `trothck` check that. `proved` for a single function means
  that this smaller program was accepted.

## Trusted

1. Lean's kernel for the proofs, and Lean's compiler and runtime for the binary `trothck`. The runtime uses GMP
   for large integers.
2. `formal/Main.lean`: reading source trees, and the exit code. For `troth serve` also the loop that reads each input and writes each output.
3. `formal/Troth/Source.lean`: that it defines what a Troth program is meant to do.
4. `crates/troth`: lexer, parser, type checker, the step to the source tree (`tree.rs`), and the way results are
   reported. Also that a program in several files is read completely, and that the list of files in the answer is right ([decision 21](docs/decisions/0021-several-files-are-one-program.md)). For `--approved` also `approved.rs`. For `troth serve` also the two functions in `checker.rs` that pass bytes on. What native programs need in addition is in
   [decision 15](docs/decisions/0015-native-code-through-rust.md) and [decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md).
5. `crates/core/src/source.rs` and `sexpr.rs`: printing source trees, and reading what `trothck` answers. A mistake in the
   reading can't turn a refusal into a yes, because the exit code must agree.
6. The operating system and the hardware.

`crates/prover` isn't trusted.

## Tested, not proved

See [PROGRESS.md](PROGRESS.md) for the latest results.
