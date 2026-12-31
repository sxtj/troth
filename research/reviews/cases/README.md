# Review of the cases that are left out, and of the shorter obligations

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. "Observed" means that a command
showed it, "inferred" that it follows from reading.

Reviewed: `45fe140` against its parent `6c094d7`: `Cases.prune` in `Lower.lean` with its proof, `vcgen --short` in `Main.lean`, how `checker.rs`,
`verify.rs` and `sha256.rs` read it, the tests and the documents.

**Result: I found no wrong contract that is accepted, no program that verified before and doesn't now, no obligation that is gone although its case
can happen, and no difference between `vcgen --short` and `vcgen`. What I found is in documents, tests and messages, and all of it is low.**

## Findings, the most severe first

| # | Finding | Severity | How I know | New? |
|---|---|---|---|---|
| 1 | "The same condition counts once" isn't true for the limit of the front end | low | observed | the sentence is |
| 2 | Not only "the cases that can happen" are left: `c` and `!c` are two conditions | low | observed | the sentence is |
| 3 | One of the two new broken checkers tests nothing, and no test looks at the names of obligations | low | observed and read | yes |
| 4 | If a line of `vcgen` can't be read, the message often shows another line | low | observed | yes |
| 5 | Other sentences in documents | low | read, one observed | yes |
| 6 | A `trothck` that prints a function that doesn't exist, or a million nested `not`s, crashes `troth` | low | observed | no |

### 1. The limit still counts every combination

KNOWN_LIMITATIONS.md says that ten nested calls of a `spec fn` with one `if` have two cases if all get the same condition. With 13 calls that is so. With 14, `troth` refuses the
program with `spec-too-large`, although `trothck` would have two cases again: `Size` in `tree.rs` multiplies cases as if all conditions were different. HANDOFF.md says that, but
KNOWN_LIMITATIONS.md, where a user would look, doesn't.

    python3 research/reviews/merged/nested.py 14 > nested.troth && troth check nested.troth

### 2. Which cases are left out

`prune` finds a condition again only if it is the same formula. HANDOFF.md says that such a value "has only the cases that can happen", and the title of the commit says something like that too.
With `spec fn w(c: bool, n: i64) -> i64 { if c { n } else { n + 1 } }`:

| Claim | Obligations before | Now | That can happen |
|---|---|---|---|
| `n <= w(c, w(c, n))` | 4 | 2 | 2 |
| `n <= w(n < 3, w(3 > n, n))` | 4 | 2 | 2 |
| `n <= w(c, w(!c, w(c, w(!c, n))))` | 16 | 4 | 2 |
| `n <= w(n < 3, w(n >= 3, n))` | 4 | 4 | 2 |
| `n <= w(c && d, w(d && c, n))` | 4 | 4 | 2 |
| `n <= w(c, w(c == true, n))` | 4 | 4 | 2 |

This only costs time. "Cases with the same condition" would be right.

### 3. Tests

- `in-full` in `a_broken_checker_proves_nothing` can't fail for the reason that it is there for. Its script does `shift; shift` for every command, so `check TREE CERTS` becomes `vcgen CERTS`
  and gives an error. I changed `read_ob` so that a line without `same` is read as `same 0`: no test notices. The real `trothck` would still decide, so nothing wrong is accepted. The script
  should pass on everything but `vcgen`, and PROGRESS.md counts this one among its 13 kinds.
- The name of an obligation, such as `postcondition-1a2b3c4d5e6f` in `--json`, is now made while reading, from a hash that goes on from one line to the next. No test in `crates/*/tests` reads a name (read), and
  `known_answers` adds only `ab`, nothing and `c`, so it never goes over the end of a block in parts. The names are right today, see below. LOG.md says that they are the same as before, but nothing would say so if that changed.
- `prune` runs after every operation and once more for the whole formula, and no test needs both. Without either one, the tests that I ran pass. A test for the second is `ensures { if c { n <= w(c, n) } else { n < w(c, n) } }`, which has 2
  obligations now and had 4. The first keeps 2^n cases from being built before they are dropped.

### 4. The wrong line in a message

`read_ob` returns before it updates `known` if a line can't be read. The other threads go on with the next lines, which count on what the bad one has, so they fail too, and `search` reports the error of
the first thread and not of the first line. With `same -1` in the second line, one run said `bad number -1`, and another `bad obligation (ob 0 0 postcondition (same 5) ..`, which is the good third line. Before, every line stood
for itself. It only matters to somebody who debugs `trothck`.

### 5. Documents

- LOG.md, section 22: "the names of obligations in the evidence" are the same as before. The evidence (`program.tree`, `program.certs`, `manifest.json`) has no names of obligations. They are in the output of `--json` (observed).
- `docs/specification/SOURCE.md` still says that a formula "is repeated for each case" of an `if` or `case` inside a term. Now it isn't for cases that contradict one around them.
- The usage text of `trothck` doesn't have `vcgen --short`.
- Decision 13 says about thousands of different uses "If they take too long, there is no answer". `TROTH_SECONDS` limits only `trothck`, and nothing limits the search as a whole (inferred, and finding 6 of [this review](../merged/README.md)).
  So `troth prove` goes on until it has an answer or uses too much memory. The front end lets the example of KNOWN_LIMITATIONS.md through up to 13 functions (observed), which would take about two minutes (inferred).
- BENCHMARKS.md has "the same in three runs" after the new numbers for the lexer and the parser now, and nothing says that there were three. README.md has 2.5 s for the matching engine, and BENCHMARKS.md 2.4.

### 6. Crashes that were there before

With `(ob 99 ..`, `status` in `verify.rs` panics (exit code 101), and with 1,000,000 nested `not`s, `troth` ends with a stack overflow. The parent does the same in both cases. Neither says "verified".

## What did not break

| Question | What I did | Result |
|---|---|---|
| Do the theorems say the same? | `Consts.lean` lists 9,259 constants with hashes of their types, and of their values unless they are proofs, for both versions | Definitions that changed: `both`, `Cases.bind`, `Cases.form`, and what Lean derives from them, from `Cases.under` and from `Spec.lower`. New: `Cases.prune`, `Cases.each`. Apart from the equations that Lean makes from definitions, the only theorem with another type is `Cases.bind_eval`, where `k` and `c` changed places. `Fn.pre_core`, `Fn.post_core` and all others are the same |
| | `Statements.lean`, `#print axioms` for the 17 theorems of `audit.sh`, `leanchecker` for `Lower` and `LowerSpec` | Compiles; only `propext`, `Classical.choice` and `Quot.sound` |
| Quantifiers | Read: `prune_pick` holds for all values of variables and all lists of values for bound variables. `.all` makes a formula of its body, so a condition about its variable never gets outside. Conditions in one `Cases` all stand at the same place | |
| `decreases` | Read: `prune []` never removes the outermost condition, so the same measures count as one without conditions | |
| Contracts mean the same | `conds.py run`: random contracts with two or three conditions again and again, in `if`, `match`, nested enums, `spec fn`s, quantifiers in quantifiers, `&&`, `\|\|`, `==>`, and indices that may be outside. My evaluator, written from LANGUAGE_SPEC.md, against both `trothck run` | 511 programs, 102,200 calls, no difference. In 477 programs `prune` left something out |
| Only impossible cases are gone | The same programs, and 1,499 of `gen.rs`: old and new core as text, after my own script has dropped every case whose conditions contradict each other | The same in all. The new one is never longer. 56 of those of `gen.rs` have another core, and 13,518 calls give the same |
| Nothing false is proved, nothing is lost | `conds.py prove`: 435 random functions, 145 of them proved, with old `troth` and `trothck`, new ones, and old `troth` with new `trothck` | The same are proved, and none that one of 40 inputs breaks. For 2 programs, only the new version has an answer within 1,500 MB |
| | `troth prove` before and after on 100 programs of `gen.rs`, 47 programs in `examples/`, `tests/run/`, `benchmarks/` and `research/models/`, and `frontend/` | The same status, counterexample and warnings for every function. In `examples/`, `benchmarks/` and the lexer, even every name is the same |
| `vcgen --short` is `vcgen` | `short.py` expands the short text itself, and compares it byte by byte | 17,910 obligations, 859 MB, no difference |
| Names | `short.py` makes them with `hashlib` from what `vcgen` prints | The same for all 17,910 |
| SHA-256 | `sha.py`: all lengths up to 300 split at every place, 3,000 longer ones in random parts, and a copy that goes on differently | 3,301 hashes as in `hashlib`, no difference between splits |
| `trothck` that prints nonsense | `fake.py`: 38 kinds for a program that holds and one that doesn't: `same` with 2^64-1, 2^64, -1, one too many or too few, twice, a list, nothing; cut off, missing, repeated and exchanged lines, no UTF-8, wrong types | An error, or fewer obligations proved. "verified" only where the real `check` accepts. Crashes: finding 6 |
| `withPtrEq` | Read: it asks for a proof that equal pointers give the same answer, and `by simp` gives it. It is only used for printing | |
| Speed | `growth.py`, see below | Nothing got slower |

## Speed

`prune` compares each condition with all around it, once for each operation on a value. I looked for the worst that the front end lets through: conditions that differ only at the end of 1,023 nodes, below hundreds of additions. `trothck core` takes
at most 0.04 s for these, as before. The limit of 1,000,000 nodes keeps the product of cases, operations and sizes small (inferred: about 2 * 10^7 compared nodes). Trees that don't come from the front end have no such limit, but could take forever before too.

Seconds of single runs. The computer was also used for other things, so only the differences count:

| Program | Obligations | `troth prove` before | Now |
|---|---|---|---|
| Ten nested calls with the same condition | 1,024, now 2 | 3.0 | 0.02 |
| The same with ten different ones | 1,024 | 5.2 | 2.2 |
| A sum of ten different `if`s | 1,024 | 4.2 | 1.4 |
| A sum of eight, and 500 additions | 256 | 112 | 5.7 |
| Six conditions of 511 nodes that differ at the end, and 100 additions | 64 | 2.2 | 0.7 |
| Two of 1,023 nodes and 600 additions, 8 times | 32 | 3.7 | 1.5 |
| `frontend/parser.troth` | 11,701, of which 2,806 got shorter | 19.4 | 10.1 |

## Do the tests notice mistakes?

`planted.py` puts them in a copy. "All tests" is the whole of `cargo test`, which passes without a mistake. "Most tests" leaves out those that compare runs: `differential`, `claims`, `native`, `serve` and `frontend`.

| Mistake | Noticed |
|---|---|
| `same` can be larger than what is known | yes, `a_broken_checker_proves_nothing` |
| Nothing is forgotten | yes, `short_obligations_are_the_same` |
| Off by one in Rust | yes, by both of these |
| Off by one in Lean | yes, by both of these |
| `vcgen --short` leaves out one formula too many | yes, by both of these |
| Formulas are never compared | yes, `short_obligations_are_the_same` |
| An obligation has its own goal among what is known | yes, by both of these |
| A formula is there twice | yes, `short_obligations_are_the_same` |
| SHA-256: no zeros if 56 bytes are left | yes, `known_answers` |
| SHA-256: only the last part counts for the length | yes, `known_answers` |
| A message shows another obligation | yes, by two older tests in `corpus` and `proofs` |
| `prune` with exchanged branches | Lean doesn't accept the proof |
| `prune` doesn't remember conditions that are false | yes, `the_same_condition_is_decided_once` |
| `prune` remembers only the innermost condition | yes, `the_same_condition_is_decided_once` |
| A line without `same` is read as `same 0` | **no**, by none of all tests |
| `prune` only for the whole formula, not after each operation | **no**, by most tests |
| `prune` only after each operation, not for the whole formula | **no**, by most tests |
| The goal before doesn't count as known, so the text is longer and still right | no, by most tests. This costs only time |

Written, but not run: "the name has only the goal", "the name has no goal" and "the hash skips a part". So that no test looks at the names (finding 3) is only read.

## Numbers in the documents

- 11,701 obligations of the parser, 2,806 of them shorter, 18 MB of text, and none with another number in the examples: observed.
- Half of the time for the parser and the lexer: the ratio is right, my seconds are higher because the computer was busy.
- 1,024 obligations of ten nested calls with different conditions in 1.2 s: I measured 2.2 s, once, on the busy computer.
- Not measured: 697 MB for the parent (688 MB now), the 1.6 s for ten sums, the 0.9 and 1.8 s for calls with 32 elements, and the number of tests in PROGRESS.md.

## What I didn't look at

- The proofs of theorems that didn't change, and `formal/audit.sh` as a whole, which builds everything from the start.
- The programs in `research/reviews/`, except those in the tables above, with old and new `troth`. This was planned, and the script can do it (`conds.py files`).
- How fast many obligations that share little are read. That happens under a lock now, one after the other. Also how long the report takes if one obligation of a large program fails, since all lines are read again for it, and before only those that failed.
- PROGRESS.md on mutants of the matching engine. The numbers are those of section 21 of the log, and I didn't run `troth mutate`.
- Contracts of loops and `prove` with repeated conditions, except those that `gen.rs` and the programs in the repository have. They are lowered by the same function.
- The tests `differential`, `claims`, `native`, `serve` and `frontend` for the last three mistakes in the table above.
- Memory of `troth` for the parser, native code, and Linux.
- Programs above the limits, and trees written by hand for `trothck` with conditions that never come from the front end.

## How to repeat

The parent has to be built in a copy, with `git archive 6c094d7`. Give its sources a new date before `cargo build` if you also copy `target/`, or cargo takes the old program for a new one.

```sh
export NEW=. OLD=COPY_OF_THE_PARENT COPY=COPY_OF_THIS_COMMIT; run="python3 tools/limit.py --seconds 200 5"; C=research/reviews/cases
(cd formal && lake env lean ../$C/Consts.lean | sort)              # in both, then diff
$run python3 $C/conds.py run 0 700                                 # values, and what is left out
$run python3 $C/conds.py prove 0 120
cp $C/dump.rs COPY/crates/troth/examples/                          # then: cargo run --release --example dump DIR 0 1500
PROVE=0 $run python3 $C/conds.py files DIR/*.troth
VERDICTS=1 $run python3 $C/short.py examples/*.troth frontend/*.troth
$run python3 $C/fake.py; $run python3 $C/sha.py; $run python3 $C/growth.py
$run python3 $C/planted.py "the hash skips a part"                 # and the other names in it
```
