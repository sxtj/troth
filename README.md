# Troth

A small systems language with contracts, and a checker for those contracts that is itself proved sound in Lean 4.
You, a search procedure or a language model may propose programs, invariants and proofs. Only `trothck`, a small
checker with a machine-checked soundness theorem, decides what counts as verified.

**Status: a research prototype, first milestone.** Programs are interpreted, everything is a value, and there are no
references, enums, generics or effects yet. See [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md). "Troth" is a working name.

```troth
fn average(a: i32, b: i32) -> i32
    requires { a <= b }
    ensures { a <= result, result <= b }
{
    a + (b - a) / 2
}
```

```
$ troth prove average.troth
average.troth:5:5: error[overflow]: the result might not fit its type (no proof found)
        a + (b - a) / 2
        ^^^^^^^^^^^^^^^
    to prove: -2147483648 <= b - a && b - a <= 2147483647
    known: a: i32
    known: b: i32
    known: a <= b
average  unproved     unknown  6/7 obligations  180/300 samples satisfy `requires`
    counterexample: a = -2147483648, b = 2147483647: fault: overflow
average.troth: NOT verified, trothck accepted 6 of 7 obligations
```

The counterexample comes from a run, not from the failed proof. `examples/bounded.troth` has a version that
verifies.

## Build

Needs Rust 1.90 and [elan](https://github.com/leanprover/elan), which gets the right Lean version.
Developed on macOS on Apple Silicon. Linux isn't tested yet.

```sh
(cd formal && lake build)      # the proofs, and the checker trothck
cargo build --release
cargo test
```

## Use

```sh
troth check FILE                      # parse and type check
troth run FILE [FUNCTION] [ARG..]     # run in the reference interpreter
troth prove FILE [--json]             # verify every contract; exit code 0 only if trothck accepts all
troth prove FILE --evidence DIR       # also write the core program, the certificates and a manifest
troth mutate FILE                     # which defects do the contracts miss?
trothck check DIR/program.core DIR/program.certs     # check exported evidence again
```

## Where to read on

- [LANGUAGE_SPEC.md](LANGUAGE_SPEC.md): the language. [examples/](examples): programs.
- [ARCHITECTURE.md](ARCHITECTURE.md): how the parts fit. [SOUNDNESS.md](SOUNDNESS.md): what is proved, and what isn't.
- [PROGRESS.md](PROGRESS.md): results so far. [ROADMAP.md](ROADMAP.md): what is next.
- [RESEARCH.md](RESEARCH.md): related work. None of the ingredients is new; see the novelty assessment.
