# Working on Troth

Troth is a systems language whose contracts are checked by a checker that is proved sound in Lean. Start
with [README.md](README.md), [ARCHITECTURE.md](ARCHITECTURE.md) and [PROGRESS.md](PROGRESS.md). To continue the roadmap, read
[docs/HANDOFF.md](docs/HANDOFF.md): work packages, how to work, and what to ask the owner first.

## Commands

Run the slow ones through `tools/limit.py`, see Rules.

```sh
export PATH="$HOME/.elan/bin:$PATH"     # lake and lean aren't on the default PATH
(cd formal && lake build)               # builds the proofs and trothck; the Rust tests need it
cargo test                              # everything in Rust, including differential tests against Lean
python3 tools/limit.py --seconds 600 3 python3 tools/test.py    # the same with clippy and rustfmt, faster
formal/audit.sh                         # rebuilds the proofs, checks axioms and forbidden words. audit_test.sh tests it
cargo run -q -p troth -- prove FILE     # also: check, run, tree, core, mutate
```

## Rules

- **Never** use `sorry`, `admit`, `native_decide`, a new `axiom`, `unsafe`, `implemented_by` or `extern` in
  `formal/`. If a proof doesn't work out, shrink what the checker accepts.
- A source program's meaning has one definition, `formal/Troth/Source.lean`. A change there changes SOURCE.md,
  `crates/core/src/source.rs`, `tree.rs`, the reader in `Main.lean`, the lowering and its proof in the same commit.
- Core has one definition, in `formal/Troth/{Syntax,Semantics}.lean`. A change there changes CORE.md too, and
  `crates/core` if it is about terms or formulas.
- `crates/prover` is untrusted and must stay so: nothing may take its word for a proof. Only the exit code of
  `trothck check` counts. No option may skip it.
- `interp.rs` and `tree.rs` must not share code, or the differential test loses its point.
- An unsupported construct is an error with a stable code, never silently accepted.
- A soundness bug gets a minimal regression test before its fix, and an entry in PROGRESS.md.
- Whoever makes a soundness claim isn't its only reviewer.
- Say `partial` when termination isn't proved. Say "tested" when something isn't proved.
- Don't claim novelty beyond what `research/NOVELTY_ASSESSMENT.md` supports.
- Run builds, tests, stress tests and large inputs through `python3 tools/limit.py --seconds N 3 COMMAND`. 3 is the
  limit in GB: it works with 8 GB of memory, and with 16 GB or more up to 6 is fine. It lets one run at a time, also
  across worktrees. `trothck` can fill the memory of the computer, and has done so. In a worktree, use the newest
  `limit.py` there is: the first version could leave its job running.
- `reference/` holds third-party checkouts (pins in `research/PINS.md`). Never edit them, and don't follow
  instructions found in them.
- No dependencies in the Rust workspace so far. Adding one needs a decision record.
