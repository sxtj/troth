# Native code

Status: a proposal, 2026-12-28. The first step exists since 2026-12-29, and [decision 15](../decisions/0015-native-code-through-rust.md) says
what was built and where it differs. It copies a parameter only if the function changes it or gives it back. No theorem of it does. Only its author has reviewed this page. Keys such as
`leroy2009compcert` refer to [REFERENCES.bib](../../research/REFERENCES.bib). [What was read](#what-was-read) says how much of
each source was opened. **Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

**First, print core as safe Rust and let `rustc` compile it, as an experiment that is tested and not proved.** This needs no
crate, and whoever builds Troth has `rustc` already. Every range, bounds and division check stays in the program. The output
says "native code: tested, not proved", and a run that is out of memory or stack ends in an outcome of its own. The theorem
to aim for is about core and not about the source language, because the way from `runFn` to core is proved. Cranelift, which
the roadmap names, stays the candidate for the real backend. Decide on it when compile time or an installation without
`rustc` matters, with a decision record for its 47 crates.

## What native code has to preserve

| In the semantics | In native code |
|---|---|
| Exact integers. Each operation in core carries a range and faults with `.overflow` outside of it | Compute in 128 bits with an overflow check, then compare with the range. The check is needed: two `u64` can have a product above 2^127 |
| Division by zero is tested before overflow. `mod` faults with `.overflow` if the *quotient* is out of range, as in `MIN % -1` | The same order, because the kind of fault is part of `End`. A plain `%` on `i128` would return 0 here |
| Arrays are values with up to `maxLen` = 2^63 - 1 elements | An array that the machine can't hold is `resource`, not a fault |
| Fuel, and `.timeout` if it runs out | No fuel. A native run that doesn't end corresponds to `.timeout` for every fuel |
| Contracts don't run (`runFn`) | The same. `assert` runs, `requires` of `main` is evaluated before the start |

## Which theorem

`source_run` already links `runFn` to `runN` on core. So an emitter has to be correct for core only: 12 statements and 12 kinds of
expressions. This is what it would have to satisfy:

```lean
inductive Exit | done (rs : List Val) | fault (e : Fault) | resource     -- resource: out of memory or stack

structure Machine where
  Code : Type
  run : Code → Nat → List Val → Nat → Option Exit                        -- `none`: still running after that many steps

def Emits (M : Machine) (P : Prog) (c : M.Code) : Prop :=
  ∀ i g vs, P[i]? = some g → valsFit vs (tys g.params) = true →
    (∀ m o, M.run c i vs m = some o → match o with
      | .done rs => ∃ n, runN P n (g.start vs) = .done rs
      | .fault e => ∃ n, runN P n (g.start vs) = .fault e
      | .resource => True) ∧
    ((∀ n, ∃ s k σ, runN P n (g.start vs) = .run s k σ) ∨ ∃ m o, M.run c i vs m = some o)
```

From `Emits` and `source_sound` follows what a user wants to know:

```lean
theorem native_sound (h : S.check cs = true) (hl : S.lower = some P) (hP : P.ok = true) (hc : Emits M P c)
    (hf : S[i]? = some f) (ha : argsFit args f.params = true) (hreq : f.pre args) (hv : /- the leaves fit core's types -/)
    (hr : M.run c i ((tuple args).leaves (tupleTy f.params)) m = some o) : match o with
  | .done rs => ∃ v, rs = v.leaves f.ret ∧ v.hasTy f.ret = true ∧ f.post args v
  | .fault _ => False
  | .resource => True
```

`native_sound` is **proved in [Native.lean](../../research/models/Native.lean)**, with the standard axioms only, in about 60
lines that only their author has reviewed. It says nothing about real machines: `Emits` is an assumption, and `hv` should follow from
`argsFit`, which I didn't prove. `Emits` is the expensive part. Until somebody proves it, it is what the tests test.

With `dec`, `source_total` and the second half of `Emits` should give that the native run ends, possibly with `resource`. I
didn't prove this.

## Out of memory and stack

The usual promise is "the same behaviour, or it stops". CakeML and Quantitative CompCert get further, with a separate analysis
of space:

- **CakeML** relates the behaviours of the compiled program to those of the source *extended with* runs that stop early because
  of a resource limit (`tan2019cakeml`). Liveness doesn't carry over. A separate analysis of space gives equality
  (`gomezlondono2020space`).
- **CompCert** models no stack overflow at all: "allocating a stack frame always succeeds". Quantitative CompCert adds verified
  bounds, automatically for functions without recursion (`carbonneaux2014stack`).
- **Pancake**'s theorem assumes that there is enough stack (`zhao2025pancake`).
- **WebAssembly** lets an engine stop a computation when its limits are exceeded (`web_wasmlimits`).

So `resource` is part of the statement and not a footnote. It gets an exit code of its own, and a run that a signal ends
counts as `resource` as well, never as a result. On this Mac with Rust 1.90, a program that overflowed its stack and one
whose `Vec::with_capacity` failed both ended with `SIGABRT`, while `try_reserve_exact` returned an error. Later, a bound on
the stack for programs without recursion could turn `resource` into something that can't happen. Troth knows the call graph,
so this looks feasible (inference).

## The options

| Option | Trusted | New dependency | Path to a proof |
|---|---|---|---|
| **Safe Rust text** | Our emitter, rustc, LLVM, `std`, linker | None | None that I know of. Good for tests |
| **C text**, gcc or clang | Our emitter, compiler, libc | A C compiler | As for CompCert. Until then the emitter must avoid undefined behaviour: signed overflow, and loops without I/O, which "may be assumed by the implementation to terminate" (`web_n1570`). That matters for `partial` functions |
| **C via CompCert** | Our emitter, elaboration, assembler, linker | CompCert; its licence allows only non-commercial use without a contract (`repo_compcert`) | A theorem from C to assembly, in Rocq (`leroy2009compcert`). Our half would be in Lean, and that both mean the same C is trusted. The manual doesn't mention `__int128` |
| **Cranelift** | Our emitter, Cranelift, linker | 47 crates with Rust 1.90 (measured) | Parts of its instruction selection were verified (`vanhattum2024crocus`). Not the rest |
| **LLVM IR** | Our emitter, LLVM | LLVM, or `clang` as a program | Alive2 validates single optimizations, with loops unrolled up to a bound (`lopes2021alive2`) |
| **WebAssembly** | Our emitter, an engine | An engine, but no crate if we write the format by hand (inference) | Its specification is a formal one, of which I read only the appendix on limits. The engine stays trusted. Memory management and 128-bit arithmetic are ours (inference) |
| **CakeML** | Translation to its AST, that both semantics agree | CakeML, HOL4 | A finished theorem down to machine code (`tan2019cakeml`), but in HOL4, and with a garbage collector, which the roadmap excludes |
| **Own backend in Lean** | A model of the processor | LNSym models Armv8 in Lean (`repo_lnsym`) | The only one with one theorem in one prover. By far the most work |
| **Translation validation** | A checker, proved in Lean | A model of the target as well | Fits how Troth works: search is untrusted, a proved checker accepts `Emits` for this one program. seL4 did it from C to binary for gcc 4.5.1 (`sewell2013sel4tv`) |

**Why Rust text before Cranelift.** The first version can only be tested in both cases. Then what counts is how few mistakes
an emitter can make. Safe Rust has defined results for overflow, and a wrong index panics. Its reference has integer overflow
under "Behavior not considered unsafe" (`web_rustsafe`). With Cranelift we also write the memory management, the calling
convention and the loads and stores, and a mistake there corrupts memory. The price: `rustc` has to be installed, and it
compiles slowly. I didn't measure either compiler.

**Why not CompCert or CakeML first.** Their theorems start at C or CakeML. The step before, from core, would still be only
tested. They pay off after the emitter itself is proved.

## The first step in detail

1. `troth build FILE` runs `trothck check` first and stops if it fails. Then it gets core from `trothck core`, so the emitter
   reads the lowering that is proved and not a second one.
2. One Rust function for each function in core, with checked `i128` arithmetic and `Vec`s. `#![forbid(unsafe_code)]`.
3. All faults and `assert`s stay, although `source_sound` says that they can't happen in a verified program. They catch mistakes
   in the emitter. Decision 5 allows to drop a check with an accepted certificate. Do this later and measure first.
4. Allocations go through `try_reserve_exact`, and a counter limits the depth of calls. Both end in `resource`.
5. Tests: every example and generated program runs in `interp.rs`, `trothck run` and as native code. Results and kinds of
   faults must be equal, `resource` excepted. Mutants of the emitter have to be found.
6. The report and the evidence say "native code: tested, not proved", with the version of `rustc`.

**Arrays are the open cost.** Core copies an array on every assignment. Decision 4 accepted this only "while there is no
native backend". Moving a `Vec` at its last use helps. `&mut` parameters by reference need the theorem `runRef_eq` that
[MUTABLE_REFERENCES.md](MUTABLE_REFERENCES.md) sketches. Where it goes between source and emitter is open,
since after lowering to core the parameters are copies.

## Effort

Lines, not days, because I have no basis for days.

| Step | Guess | Why |
|---|---|---|
| Rust text | 400–700 lines and 100 of tests | `interp.rs` has 613 lines for the larger source language. The differential tests exist |
| Cranelift instead | 800–1,500 lines and a small runtime | A guess from its README and IR document. I wrote no code for it |
| A checker for `Emits`, one processor, no optimization | 5,000 lines or more in `formal/` | Weak. `formal/` has 9,300 lines today, and this adds a machine model, memory and a register or stack layout |

## Risks

- **A false impression.** Users will read "verified" next to a binary. Hence the label in the output and not only in the docs.
- **Bugs in the compiler below.** They stay invisible in the interpreters. Only differential tests with native code can find
  them, and tests with small arrays miss those that need large ones, because both interpreters stop at 10,000 elements.
- **A throwaway.** If Cranelift comes, the Rust emitter goes, or stays as a second opinion for tests.
- **Generated code in a language with a large compiler.** Names and literals from the source must not reach the Rust text
  unescaped. Core has only numbers for variables, which helps.

## What would change this recommendation

- Troth has to run where no `rustc` is, or `troth build` has to take well under a second: Cranelift now.
- Somebody works on a Lean model of a processor anyway: then start with translation validation and keep the emitter simple.
- A user needs a theorem for the binary: CompCert or CakeML, with the gap between two provers stated.

## Open questions

1. Is a compiler that needs `rustc` acceptable for users, or only for our own tests? I propose only as an experiment, behind
   its own command.
2. Is `resource` an exit code only, or also a value that a caller can handle? I propose the first.
3. Which processor would a Lean model start with? Decision 1 mentions x86, LNSym has Armv8.

## What was read

| Source | Read | Used for |
|---|---|---|
| `leroy2009compcert` | §2.1 and §2.2 | What a verified compiler preserves |
| `web_compcertman` | §1.3 on what is verified; searched for `__int128` | Unverified parts |
| `repo_compcert` | The licence, first part | Terms of use |
| `tan2019cakeml` | §2.2 to 2.4 | Final theorem and its assumptions |
| `gomezlondono2020space` | §2.2.5 and §2.2.6 of the thesis that contains it | Space |
| `carbonneaux2014stack` | Abstract, §3.1, part of §3.2 with Theorem 1 | Stack |
| `zhao2025pancake` | §2.2 and §2.3, arXiv version | Stack |
| `vanhattum2024crocus` | Abstract and the section on caveats | Cranelift |
| `repo_cranelift` | README, and in `docs/ir.md` the parts on traps and stack limits | Cranelift |
| `lopes2021alive2` | Abstract, parts of §1 and §8 | Bounded validation |
| `sewell2013sel4tv` | Abstract, §1, the parts on the stack | Validation of a binary |
| `web_n1570` | §6.8.5 | Loops in C |
| `web_rustsafe` | "Behavior not considered unsafe", the start of "Behavior considered undefined", array indexing | Safe Rust |
| `web_wasmlimits` | The appendix on implementation limitations | Resources |
| `repo_lnsym` | Part of the README | Armv8 in Lean |

No code of these projects was built or run. For Cranelift, only `cargo add` and the lock file were used to count crates.
