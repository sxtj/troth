# Contributing

Thanks for looking. Questions, reports, programs that don't verify, and changes are all welcome.

| You have | Go to |
|---|---|
| A question, an idea, or a program that you can't get verified | [Discussions](https://github.com/sxtj/troth/discussions) |
| A false contract that `troth prove` accepts | [Soundness bug](https://github.com/sxtj/troth/issues/new?template=soundness.yml) |
| Anything else that is wrong, also in the documents | [Bug](https://github.com/sxtj/troth/issues/new?template=bug.yml) |
| A small fix | A pull request, right away |
| A new language feature, or a change to `formal/` | A discussion first, so that you don't work for nothing |

Good places to start:

- Read `formal/Troth/Source.lean`, which defines what a program means, and say where it differs from
  [LANGUAGE_SPEC.md](LANGUAGE_SPEC.md) or from what you would expect. Nobody independent has reviewed it yet.
  [docs/READING_THE_LEAN.md](docs/READING_THE_LEAN.md) says what belongs to it, and what each definition should be.
- Write a program with a contract, and report what was confusing or didn't verify.
- Try `troth` on Linux or Windows.
- Pick something from [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md) or [ROADMAP.md](ROADMAP.md).

## Build and test

You need Rust 1.90 or later, and [elan](https://github.com/leanprover/elan) for Lean.

```sh
(cd formal && lake build)      # first, because the Rust tests run trothck
cargo test
cargo fmt --check
cargo clippy --all-targets -- -D warnings
```

The last three together, with the parts side by side: `python3 tools/limit.py --seconds 600 3 python3 tools/test.py`.

If you changed anything in `formal/`, also run

```sh
formal/audit.sh                # builds from scratch, checks the axioms and the statements of the theorems
formal/audit_test.sh           # plants faults in copies, so it depends on the text of audit.sh, Lower.lean and LowerSound.lean
```

The random tests take more programs if you ask: `PROGRAMS=60000 cargo test --release --test differential`.

## Add a test

- **A program that must be rejected**: a file in `tests/negative/`, with the error's code in its first line:
  `// error: type-mismatch`.
- **A program with a known result**: a file in `tests/run/`, with lines such as `// run: main 5 => 2`. A fault is written by
  its name: `// run: main 0 => div-zero`.
- **Something about proofs**: `crates/troth/tests/proofs.rs`. Test a true claim together with a similar false one, so that a
  checker that accepts everything fails.

## Rules

[ARCHITECTURE.md](ARCHITECTURE.md) explains the parts. These rules keep the word "verified" meaningful:

- No `sorry`, `admit`, `native_decide`, new `axiom`, `unsafe`, `implemented_by` or `extern` in `formal/`. If a proof doesn't
  work out, make the checker accept less.
- `crates/prover` stays untrusted. Only the exit code of `trothck check` counts, and no option may skip it.
- `interp.rs` and `tree.rs` don't share code. Comparing them is how they are tested.
- What isn't supported is an error with a stable code. Nothing is accepted silently.
- A soundness bug gets a test that fails, then its fix, and an entry in [PROGRESS.md](PROGRESS.md).
- Whoever makes a claim about soundness isn't its only reviewer.
- Documents say "tested" where nothing is proved, and "partial" where termination isn't proved.
- A new Rust dependency needs a [decision record](docs/decisions/README.md). There are none so far.
- The meaning of a source program has one definition, `Source.lean`. A change to it changes
  [SOURCE.md](docs/specification/SOURCE.md), `source.rs`, `tree.rs`, the reader in `Main.lean`, and the lowering with
  its proof, in the same pull request.

## Send a change

1. Fork the repository, and make a branch from `main`.
2. Keep it to one topic. Explain why in the commit message; the change itself shows what.
3. Run the commands above. GitHub runs them again on macOS and Linux.
4. Open a pull request, and fill in the short template.

| Step | Who |
|---|---|
| Open a pull request | Anyone, from a fork |
| Let GitHub run the tests for it | A maintainer, each time, for people without write access |
| Review and approve it | The owners in [CODEOWNERS](.github/CODEOWNERS). GitHub asks them by itself. Other reviews help, but don't count as approval |
| Merge it | A maintainer, once the tests pass on Linux and macOS, `formal/audit.sh` passes, an owner has approved the last version, and all comments are resolved |

Nobody can push to `main` directly, and nobody can merge while a test fails. Nobody can approve their own pull request, so the
owner, who is the only maintainer so far, may merge their own without an approval. That isn't a review, and the rule about soundness
claims above still holds.

You may use AI tools. Say so in the pull request, read what they wrote, and be ready to explain it. The same rules
and reviews apply.

Contributions are under [MIT](LICENSE-MIT) and [Apache-2.0](LICENSE-APACHE), as the README says.

## Debugging

- **What does the compiler make of my program?** `troth tree FILE` prints the typed source tree, and `troth core FILE` the
  core program that `trothck` makes of it. If the tree is wrong, look in `crates/troth/src/tree.rs` or
  `types.rs`. If the tree is right and core is wrong, look at `formal/Troth/Lower.lean`, although that is proved.
- **Which obligations are there?** `trothck vcgen TREE` prints them, and `troth prove FILE --json` shows all of them with
  their hypotheses.
- **The two interpreters disagree.** A failing `differential` test prints the program and its arguments. Compare
  `troth run` with `trothck run TREE`, which reads calls such as
  `(run 0 1000 (5))` from standard input: function 0, 1,000 steps, argument 5.
- **`troth prove` accepts something false.** Export the evidence with `--evidence DIR`, and find the smallest program that
  still shows it.
- **Something uses too much memory.** `troth` stops `trothck` at 4 GB, but several of them together once took down the
  computer of the author. For tests, builds and large inputs, put `python3 tools/limit.py 3` in front of the command. It
  runs one such command at a time on the whole computer, and stops everything that the command started at 3 GB, when the
  computer runs short of memory, or when it is stopped itself. `--seconds` limits the time, `--log FILE` records
  time and memory, and `python3 tools/limit.py --stop` ends whatever is running.

## How we treat each other

Be kind and stay with the subject. Criticize ideas and code, not people. No insults, harassment, or publishing of
somebody's private information. Maintainers may edit or remove what breaks this, and may block people who keep doing it.
If somebody bothers you, [tell GitHub](https://docs.github.com/en/communities/maintaining-your-safety-on-github/reporting-abuse-or-spam).
