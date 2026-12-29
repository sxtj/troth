# Review of the join after an `if`

Scripts of the review of commit 558b6c4. All of them run from the root of the repository after `lake build` in `formal/` and
`cargo build --release`, and under `tools/limit.py`. `NAME=TROTH:TROTHCK` stands for a `troth` with the `trothck` that it
should use, so generators can be compared. The old generator is this tree with `SymExec.lean` from commit c859624, and the old
search is `crates/prover/src/search.rs` from the same commit.

| File | What it does |
|---|---|
| `fuzz.py` | Generates programs whose claims are known to be true or false, and reports false ones that are accepted and true ones that one generator loses, reduced |
| `one_if.troth`, `products.troth` | Correct functions with one or two `if`s. `compare.py` says which generator proves which |
| `mutants.py` | Plants 34 bugs in the definitions of `SymExec.lean`, and reports whether the proofs, the tests and `fuzz.py` notice |
| `measure.rs` | Obligations, sizes and times for programs with n branches. Copy it to `crates/troth/examples/` |
| `machine13.troth` | A `match` with 13 arms that the old generator proves and this one doesn't |
| `adapted.py` | Which of the planted bugs leave `Fn.obs_sound` true, by changing the proofs along |
| `keep.diff` | `SymExec.lean` with equations after a join only for an arbitrary choice of variables. Its proofs build |

```sh
run="python3 tools/limit.py --seconds 180 4"
new=target/release/troth:formal/.lake/build/bin/trothck
$run python3 research/reviews/joins/fuzz.py /tmp/fuzz 1 300 new=$new old=OLD_TROTH:OLD_TROTHCK
$run python3 research/reviews/joins/compare.py research/reviews/joins/products.troth new=$new old=OLD_TROTH:OLD_TROTHCK
python3 tools/limit.py --seconds 180 6 python3 research/reviews/joins/mutants.py /tmp/mutants drops-one-more no-reserve
```

`fuzz.py` reads SIZE (statements, `"8 12"`), PER (functions in one file), SHRINK and NOMUL (no claims about products). Large
programs need a small PER, because the old generator runs out of memory.

`mutants.jsonl` and `measurements.txt` are the results on 558b6c4. In `mutants.jsonl`, `tests` leaves out the two tests that this
review added, `joins_around_other_statements` and `kinds_and_places`. `output` is a hash of the obligations; `dc3af6ee` is that of
the generator without a bug.
