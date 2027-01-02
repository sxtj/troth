# Architecture

One rule shapes everything: **anything may propose, only a small proved checker decides.**

```
 source.troth, one file or several
     │  crates/troth: lexer, parser, types, tree               trusted, tested against interp
     ▼
 source tree (S-expressions)                                   docs/specification/SOURCE.md
     │  trothck vcgen: lower to core, walk it                  Lean
     ▼
 obligations ──► crates/prover: search ──► certificates        untrusted
     │                                          │
     └──────── trothck check (lowers the tree and computes the obligations again) ──► exit 0 or 1
                                                               Lean, proved sound

 source tree ──► trothck core ──► crates/troth/src/native.rs: Rust text ──► rustc ──► program
                 lowering proved, printing tested ... tested              trusted
```

## Parts

| Path | What it does | Trusted? |
|---|---|---|
| `formal/Troth/Source.lean` | Source trees and what they mean | It is the definition |
| `formal/Troth/Lower.lean` | Source tree to core. `Columns`, `LowerSpec`, `LowerExp`, `LowerRun`, `LowerCall` and `LowerSound` prove that it keeps the meaning | Proved |
| `formal/Troth/Serve.lean`, `Link.lean` | A step function in a loop over a list of inputs, what its outputs satisfy, and when it never has to check `requires` | Proved |
| `formal/Troth/Syntax.lean`, `Semantics.lean` | Core language and its executable small-step semantics | Proved to agree with `Source.lean` |
| `formal/Troth/Typing.lean` | Core type checker, and type safety | Proved |
| `formal/Troth/Hoare.lean`, `Total.lean` | Weakest preconditions; safe runs; termination by rank and measure | Proved |
| `formal/Troth/VCGen.lean`, `SymExec.lean` | Symbolic execution that produces first-order obligations | Proved |
| `formal/Troth/Check.lean` | Certificate checker and the theorems about core | Proved |
| `formal/Troth/Erasure.lean` | Removing ghost code doesn't change a run | Proved |
| `formal/Main.lean` | `trothck`: reads source trees and certificates, prints verdicts, and runs `start` and `step` on real input | Trusted (parsing, exit code, the loop) |
| `crates/core` | Source trees, formulas and certificates in Rust, and their text format | Trusted (printing trees) |
| `crates/troth` | Compiler front end, reference interpreter, command line | The step to the tree and reporting are trusted |
| `crates/troth/src/native.rs`, `unread.rs`, `sink.rs`, `native_runtime.rs` | Core to Rust text, for `troth build` | Trusted for the native program, not for a verdict |
| `crates/prover` | Certificate search | Untrusted |
| `crates/troth/src/cache.rs` | Certificates from earlier runs, if `TROTH_CACHE` names a file | Untrusted |
| `frontend/` | A lexer and a parser of Troth, in Troth. A test of the language, compared with the Rust | Not used by the compiler |

## Choices that matter

- The **obligations are computed inside the checker**. The search only sees a copy, so a wrong or forged
  obligation can lose a proof but not fake one.
- The **core language is small**: ranged integers and arrays of them. Structs, enums, tuples, booleans and
  arrays of structs are flattened by the lowering, so the proofs about obligations don't deal with them. Only `permutation` has to know which arrays belong together.
- **Checked operations stay in the program.** A proof says that no check fails; it doesn't remove checks.
- **The source language has a meaning of its own in Lean**, and the theorems are about that. The lowering inside
  `trothck` is proved, so nobody has to trust or even read the core program.
- **Two interpreters.** `crates/troth/src/interp.rs` runs the typed program in Rust. `trothck run` runs the tree in the
  Lean semantics. They share no code, and the test suite compares them on generated programs. That tests what is left
  unproved: the step from the typed program to the tree, and whether `Source.lean` says what we mean.
- **An approved contract is proved again, not compared.** With `--approved`, `approved.rs` appends functions to the source tree that have the approved contracts and only call those of the program. `trothck` treats them as
  any others ([decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)).

Reasons and costs are in [docs/decisions](docs/decisions/README.md). What the theorems say, and what they leave
out, is in [SOUNDNESS.md](SOUNDNESS.md).
