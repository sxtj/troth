# Review of the merged compiler

Reviewed: `4bd816c`, the merge of the two lines that end in `32037c2` (joins, stronger `source_run`) and `b9f1caf` (`&mut`), with
what was changed afterwards. Done by an AI reviewer (Claude) that wrote none of that code. It also wrote the fixes `f7910dd`, `146c05b` and
`26cdb56`, with tests in `0b0a226`, so nobody but their author has reviewed those. "Observed" means that a command showed it, "inferred" that it follows from reading.

**No false claim was accepted, and no statement got weaker by the merge.** What was found loses time, memory, proofs or answers.

## Findings

1. **A specification costs 2^n obligations for n `if`s in one term, and memory for 4^n. Medium, open** (observed). This is why random
   program 5461 needed more than 5.5 GB. See below.
2. **The limit on memory could stop working, or a test could hang. Medium, fixed** (observed). `Watched::spawn` starts one process at a
   time, but `ps` and `footprint` were started next to it. A `trothck` from another thread could then keep the pipe of `ps`
   open, and `limits::memory` waited until it ended: 3 of 1,390 measurements next to 400 starts, for the 4 s that these processes ran.
   If the watcher `sh` gets the pipe, the wait lasts until `troth` ends (inferred). In `troth` that would end the limit on `troth`
   itself, in tests with several threads it would hang. After the fix: none of 5,972 next to 1,200 starts. Test: `one_process_is_started_at_a_time`.
3. **`troth prove` failed because of old files. Low, fixed** (observed, by accident). A `troth` that is killed together with its
   watcher, as `limit.py` does, leaves its directory. A later `troth` with the same process number said "not verified: can't create ..: File
   exists". Test: `files_of_an_earlier_process_are_no_obstacle`.
4. **`claims.rs` with 6,000 programs panicked in the merged state. Low, fixed** (observed for the programs, inferred for the panic).
   Seeds 2740 and 4641 are too large for the compiler, which `differential.rs` allows and `claims.rs` didn't.
5. **The search lost some proofs with `*`, `/` and `%` after `if`s. Low, open** (observed). Of 24,346 obligations of `arith.py`, the merged
   search proves 151 that `32037c2` doesn't, and loses 13, such as `x % 6 <= a * a`. The cause is that `undecided_factor` waits for
   `LATE`. Without that, all 13 are back, but 4 others in the same files are lost, and in 100 more files 19 for 2 gained. So the
   merged choice is the better one, and a third attempt would give both, for more time when all fail.
   That it only looks at factors if there were products loses nothing here: without that condition, the same are proved.
6. **Giving up takes up to 8 times as long as before. Low, open** (observed). With products, both attempts use up 100 million steps: 7.2 s
   for one obligation against 0.9 s, and 18.6 s against 2.3 s for 12 of them. Memory stays small, 272 MB for those 12. Nothing limits
   the time of the search as a whole: `TROTH_SECONDS` is only for `trothck`.
7. **Messages, low, open.** A `trothck` that was killed gives "not verified: trothck check: " without a reason (observed). If the second
   attempt of the search runs out of steps, the reason of the first is shown, so "no proof found" can stand for "gave up" (inferred). "Gave up
   after too much work" also stands for a context with more than 5,000 facts, however fast that was reached (inferred).
8. **The time limit ends with the output. Low, open** (observed with a fake checker). If `trothck` closed its output and went on, `troth`
   would wait without a limit. The real one doesn't do that. The exit code still decides.
9. **`troth` can leave `trothck` running in two rare cases. Low, open** (inferred). `trothck` starts before the watcher hears of it, so a
   SIGKILL for `troth` in between leaves it running. In the first call, that is as long as it takes to start `sh`. And if reading the output fails, `call`
   returns without killing `trothck`, and waits for it without a limit. In all other cases that were read or that the tests cover, it is stopped.

After the review, the author of the reviewed code fixed the first of the messages in 7: it now says which signal or exit code ended
`trothck`. The other two are open.

## Program 5461

The number belongs to the generator before `&mut`, `gen.rs` of `a366561`. The merged generator makes another, harmless program from it.

- **Process**: `troth` itself, or the test. `trothck` needs 12 MB for `core` and 57 MB for `vcgen`. `trothck check` wasn't measured for
  5461, but for `nested.py 10` it needs 18 MB (observed).
- **Phase**: reading what `trothck vcgen` prints. The program has 7 KB, its tree 40 KB, its core 713 KB and its obligations 562 MB.
- **Construct**: `ensures { .. <= weigh2(e, weigh2(e, weigh2(e, n))) }`, where `weigh2` is a `spec fn` with a `match` that has 12 ways through
  it. The lowering moves an `if` or `match` out of a term by repeating the formula for each case, so this is 12^3 = 1,728 conjuncts. Each
  becomes an obligation, and has all the earlier ones as hypotheses.

`nested.py` makes the smallest program that was found, with 183 bytes for n = 10:

| n | Obligations | Their text | Peak of `troth prove` before | Now |
|---|---|---|---|---|
| 8 | 256 | 9 MB | 325 MB | 134 MB |
| 9 | 512 | 42 MB | 1,392 MB | 504 MB |
| 10 | 1,024 | 186 MB | stopped at 4 GB | 2,083 MB |
| 11 | 2,048 | 814 MB | stopped at 4 GB | stopped at 4 GB |

A sum of n such calls costs a little more. `if`s and `match`es that are formulas themselves don't multiply: 12 of them in a
conjunction, nested or as a chain give 1 to 36 obligations. `troth` now reads one obligation at a time instead of holding the parsed text of all. That is a third
of the memory, not a cure: 5461 should still be too large (inferred). `PROGRAMS=6000` for `claims.rs` now passes in 57 s with a peak of
1.8 GB. That is no evidence of a cure either: the old program 5461 isn't among these, and before the change they took 4.3 GB with six threads. A cure would be an error of the front end when the cases of a formula multiply beyond a limit, since `spec-too-large` counts
before they do, or obligations for the conjuncts of one formula that don't repeat each other, which changes `obsOf` and its proof.

## Checked

| What | How | Result |
|---|---|---|
| Statements against the parents | `Parents.lean` derives `source_run` of both parents from the merged one, for `32037c2` with functions without `&mut`. The other three were compared as text with `b9f1caf` | Not weaker |
| "Determined by what core returns" in SOUNDNESS.md | `leaves_inj` in `Parents.lean` | Proved |
| Definitions | Read `Source.lean`, `Fn.lower`, `Stmt.walk`, `Sym.join`, `mentions`, `Fn.obs` and what `trothck check` does, and the definitions and theorems of `Check.lean`, `Syntax.lean` and `Semantics.lean`, against SOUNDNESS.md, SOURCE.md and CORE.md, with every lemma and rule in its tables | Nothing vacuous or weaker found |
| `formal/audit.sh`, `formal/audit_test.sh` | Run on the merged tree | ok, all planted faults found |
| `live` drops nothing about final values | `fixes/live.py` on 201 programs of `twins.py` with 62,396 obligations | 710,748 hypotheses left out, none about a variable that is still mentioned. With `.ret` planted as reading nothing, 30 of 30 programs are noticed |
| `&mut` against values and tuples | `twins.py`: 206 pairs of files with 12 functions each, with `if`, loops, early `return`, `match`, calls, `old` and `final` | 62,076 of 63,901 obligations proved, the same ones in both |
| Search | `arith.py` with 425 files; goals with up to 16 factors, 40 `if`s and 20 stores | No panic, nothing endless, no single goal above 8 s. See 5 and 6 |
| A `trothck` that is killed after printing good verdicts | Fake checker | "not verified", exit code decides |
| The whole of `tools/test.py` with the fixes | | ok |

## Not checked

- The proof scripts, the lexer, and what the other reviews cover.
- The four fixes by anybody else, and anything on Linux.
- Whether a case where the watcher `sh` keeps the pipe of `ps` really happens. It is a window of microseconds when `troth` starts its first checker.
- `twins.py` has no arrays, quantifiers or recursion.
- Program 5461 with the changed reader.

## Scripts

From the root, after `lake build` and `cargo build --release`:

```sh
run="python3 tools/limit.py --seconds 280 6"
(cd formal && python3 ../tools/limit.py 6 lake env lean ../research/reviews/merged/Parents.lean)
$run python3 research/reviews/merged/twins.py target/release/troth DIR 1000 200
$run python3 research/reviews/merged/arith.py DIR 100 400 new=target/release/troth:formal/.lake/build/bin/trothck old=OLD_TROTH:OLD_TROTHCK
python3 research/reviews/merged/nested.py 9 > DIR/nested.troth; $run target/release/troth prove DIR/nested.troth
```

`race.rs` shows finding 2: copy it to `crates/troth/examples/`, and run it with `6 400`.
