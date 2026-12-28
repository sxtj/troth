# Architecture

One rule shapes everything: **anything may propose, only a small proved checker decides.**

```
 source.troth
     │  crates/troth: lexer, parser, types, lower              trusted, tested against interp
     ▼
 core text (S-expressions)                                     docs/specification/CORE.md
     │  trothck vcgen                                          Lean
     ▼
 obligations ──► crates/prover: search ──► certificates        untrusted
     │                                          │
     └──────── trothck check (regenerates the obligations from the core text) ──► exit 0 or 1
                                                               Lean, proved sound
```

## Parts

| Path | What it does | Trusted? |
|---|---|---|
| `formal/Troth/Syntax.lean`, `Semantics.lean` | Core language and its executable small-step semantics | It is the definition |
| `formal/Troth/Typing.lean` | Core type checker, and type safety | Proved |
| `formal/Troth/Hoare.lean`, `Total.lean` | Weakest preconditions; safe runs; termination by rank and measure | Proved |
| `formal/Troth/VCGen.lean`, `SymExec.lean` | Symbolic execution that produces first-order obligations | Proved |
| `formal/Troth/Check.lean` | Certificate checker and the headline theorems | Proved |
| `formal/Troth/Erasure.lean` | Removing ghost code doesn't change a run | Proved |
| `formal/Main.lean` | `trothck`: reads core text and certificates, prints verdicts | Trusted (parsing, exit code) |
| `crates/core` | The core syntax tree in Rust, and its text format | Trusted (printing) |
| `crates/troth` | Compiler front end, reference interpreter, command line | Lowering and reporting are trusted |
| `crates/prover` | Certificate search | Untrusted |

## Choices that matter

- The **obligations are computed inside the checker**. The search only sees a copy, so a wrong or forged
  obligation can lose a proof but not fake one.
- The **core language is small**: ranged integers and arrays of them. Structs, tuples and booleans are
  flattened by the compiler, so the proofs don't deal with them.
- **Checked operations stay in the program.** A proof says that no check fails; it doesn't remove checks.
- **Two interpreters.** `crates/troth/src/interp.rs` runs the typed source tree. `trothck run` runs the lowered
  core. They share no code, and the test suite compares them on generated programs, because the lowering between
  them isn't proved.

Reasons and costs are in [docs/decisions](docs/decisions/README.md). What the theorems say, and what they leave
out, is in [SOUNDNESS.md](SOUNDNESS.md).
