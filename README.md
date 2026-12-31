<h1>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/logo/troth-dark.svg">
    <img alt="Troth" src="docs/logo/troth-light.svg" width="340">
  </picture>
</h1>

[![CI](https://github.com/sxtj/troth/actions/workflows/ci.yml/badge.svg)](https://github.com/sxtj/troth/actions/workflows/ci.yml)
[![License: MIT or Apache-2.0](https://img.shields.io/badge/license-MIT%20or%20Apache--2.0-blue)](#license)

A small systems language with contracts, and a checker for those contracts that is itself proved sound in Lean 4.
You, a search procedure or a language model may propose programs, invariants and proofs. Only `trothck`, a small
checker with a machine-checked soundness theorem, decides what counts as verified.

> **Status: a research prototype.** Don't use it for anything that matters yet. Programs are interpreted, everything is a
> value, and there are no references except `&mut` parameters, no generics and no effects. The syntax will change, and "Troth" is a working name.
> See [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md).

[Example](#an-example) · [Install](#install) · [Use](#use) · [Performance](#performance-so-far) ·
[What is proved](#what-is-proved) · [Guide](docs/GUIDE.md) · [Contribute](#contribute)

## An example

This average looks right, and the usual overflow bug of `(a + b) / 2` seems to be fixed:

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
average  unproved     unknown  6/7 obligations  251/300 samples satisfy `requires`
    counterexample: a = -2147483648, b = 2147483647: fault: overflow
average.troth: NOT verified, trothck accepted 6 of 7 obligations
```

`b - a` can still overflow, and `troth` found numbers that do it. The counterexample comes from running the function,
not from the failed proof. [`examples/bounded.troth`](examples/bounded.troth) has a version that verifies.

More programs, all verified: [binary search](examples/binary_search.troth), [selection sort](examples/sort.troth),
[ring buffer](examples/ring_buffer.troth), [ledger](examples/ledger.troth), [state machine](examples/orders.troth) and [four others](examples/README.md).

## Install

You need Rust 1.90 or later and [elan](https://github.com/leanprover/elan), which gets the right version of Lean.

```sh
git clone https://github.com/sxtj/troth && cd troth
(cd formal && lake build)              # the proofs, and the checker trothck
cargo install --path crates/troth      # the command troth
troth prove examples/binary_search.troth
```

Keep the folder: `troth` uses the `trothck` in it. To use another one, set `TROTHCK` to its path. Developed on macOS on Apple
Silicon. The tests also run on Linux. Windows hasn't been tried.

## Use

```sh
troth check FILE                      # parse and check types
troth run FILE [FUNCTION] [ARG..]     # run in the reference interpreter
troth prove FILE [--json]             # verify every contract; exit code 0 only if trothck accepts all
troth prove FILE --evidence DIR       # also write the source tree, the certificates and a manifest
troth contracts FILE FUNCTION..       # print contracts, for somebody to approve
troth prove FILE --approved APPROVED  # also prove that these contracts still hold
troth mutate FILE                     # which defects do the contracts miss?
troth serve FILE                      # prove `start` and `step`, then run them on standard input and output
troth build FILE PROGRAM              # an experiment: prove it, then compile it with rustc. Tested, not proved
troth build FILE PROGRAM --no-copies  # the same, but refuse a program that copies an array
trothck check DIR/program.tree DIR/program.certs     # check exported evidence again
```

[The guide](docs/GUIDE.md) verifies a first program step by step, and says
[what to do when a proof fails](docs/GUIDE.md#when-a-proof-fails). [LANGUAGE_SPEC.md](LANGUAGE_SPEC.md) is the
reference.

## Performance so far

`troth prove` from start to end, on an Apple M3 Pro. Each time is the median of 7 runs.

| Program | Lines | Obligations | Time |
|---|---|---|---|
| [binary_search](examples/binary_search.troth) | 41 | 39 | 25 ms |
| [prefix_sums](examples/prefix_sums.troth) | 46 | 58 | 28 ms |
| [ledger](examples/ledger.troth) | 48 | 60 | 28 ms |
| [bounded](examples/bounded.troth) | 61 | 39 | 29 ms |
| [sort](examples/sort.troth) | 52 | 53 | 30 ms |
| [buffer](examples/buffer.troth) | 66 | 70 | 30 ms |
| [array_ops](examples/array_ops.troth) | 128 | 103 | 46 ms |
| [orders](examples/orders.troth) | 88 | 69 | 83 ms |
| [ring_buffer](examples/ring_buffer.troth) | 81 | 66 | 197 ms |

These programs are small. There are three larger ones: a [matching engine](examples/loops/matching.troth) with 783 lines takes 5 s, and a [lexer and a parser of Troth](frontend/README.md) take 1.4 and 7 s. Some things grow badly: a claim about all
elements of an array after nine `if`s that each change one needs a `prove` in between. Native code takes 1 to 1.5 times as long as
Rust by hand in four small programs. There is no comparison with other verifiers. [BENCHMARKS.md](BENCHMARKS.md) has the details and how to repeat them.

## What is proved

If `trothck` accepts a program, then for all inputs that satisfy `requires`:

- **no run faults**: no overflow, no division by zero, no index out of bounds and no failed `assert`;
- if a function returns, **`ensures` holds** for its result;
- every **`prove`, loop invariant and `requires`** that the run comes to is true;
- a function reported as `total` **does return**.

This is a theorem in Lean, about the program's typed syntax tree. The step from the text to that tree isn't proved.
It is tested, with 60,000 random programs among other things. Lean itself, the operating system and the hardware are
trusted too. [SOUNDNESS.md](SOUNDNESS.md) has the exact statements and what they leave out.

None of the ingredients is new. [RESEARCH.md](RESEARCH.md) names the related work.

**How it was made.** AI agents (Claude) wrote most of the code, the proofs and the documents, directed by the owner of this
repository. The reviews in [PROGRESS.md](PROGRESS.md#reviews) were done by agents too. Nobody independent has reviewed the
definitions that the theorems rest on. If you know Lean, that is the most useful thing that you could do here.

## Contribute

- **Questions and ideas**: [Discussions](https://github.com/sxtj/troth/discussions).
- **Bugs**: [open an issue](https://github.com/sxtj/troth/issues/new/choose). A false contract that `troth prove` accepts is the
  most important kind.
- **Code and documents**: [CONTRIBUTING.md](CONTRIBUTING.md) says how to build, test and send a change.
- **What is next**: [ROADMAP.md](ROADMAP.md).

## Where to read on

| Document | About |
|---|---|
| [docs/GUIDE.md](docs/GUIDE.md) | A first program, the commands, and what to do when a proof fails |
| [LANGUAGE_SPEC.md](LANGUAGE_SPEC.md) | The language |
| [ARCHITECTURE.md](ARCHITECTURE.md) | How the parts fit together |
| [SOUNDNESS.md](SOUNDNESS.md), [THREAT_MODEL.md](THREAT_MODEL.md) | What is proved, what is trusted, and what could go wrong |
| [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md) | What doesn't work |
| [PROGRESS.md](PROGRESS.md), [BENCHMARKS.md](BENCHMARKS.md) | Test results, reviews and measurements |
| [docs/decisions](docs/decisions/README.md) | Why things are the way they are |

## License

[MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), whichever you prefer. Unless you say otherwise, anything that you
contribute is under both, without further conditions.
