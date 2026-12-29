# Review of the fixes of the reviews

Reviewed: `5e657b1` with what it builds on since `22f6a16` (audited runs, `source_claims`, `Statements.lean`,
`unreachable-code`, the warnings and numbers of `troth prove`), and `5e657b1..8bedcd4` (`live` in `SymExec.lean`, the lemma
`mulcong`, the stronger `source_run`, `Term::read` and `Form::read`, the search and its simplex). The reviewer was an AI agent that
wrote none of that code. It also wrote the fixes below, so nobody but their author has reviewed those.

**No false claim was accepted, and the definitions and statements say what SOUNDNESS.md, SOURCE.md and CORE.md say.** What
was wrong could only lose proofs, weaken a test, or miss a warning.

## Found

1. **`formal/audit_test.sh` failed** (observed). It planted a weaker theorem by replacing text of `source_run` that the stronger
   statement no longer has. So nothing was planted, and the audit passed on that copy. CI runs this script, so it would have
   failed too (inferred). Fixed: it finds all eleven faults again.
2. **The search was exponential in the number of `if`s before a product** (observed). For `s = s + 1` in n `if`s and then
   `s * x`, it split on every condition before it had tried anything else: 0.07 s for n = 8, 0.87 s for 12, no proof from 14 on.
   `5e657b1` proves n = 30 in 0.19 s. Splitting later removes the doubling, 0.29 s now. Test: `factors_after_many_branches`.
   **Not all of it is back**: the fixed search proves n = 34 and gives up after too much work from 36 on, `5e657b1` proves 40 and
   gives up from 44 on. `rows.py` shows it.
3. **Two factors improved each other's bounds by 1 until the search gave up** (observed). `gcd` in
   `benchmarks/programs/integers.troth` was no longer proved, though BENCHMARKS.md says so, and no test ran these programs.
   Fixed with at most two derived bounds for each side of a factor on a path. Test: `benchmark_programs`. The price is that a proof
   that needs a third improvement of the same bound is lost. None was seen.
4. **`unreachable-code` missed code after a value that always returns** (observed), such as
   `let x: i64 = if c { return 1; } else { return 2; }; prove 1 == 2; x`. That was "verified, 0 of 0 obligations", which is what
   the error is for. Fixed for the statements that follow. Tests: `code_after_something_that_returns`,
   `tests/negative/unreachable_after_let.troth`. **Open**: later code in the same statement still isn't reported, so
   `if (if c { return; } else { return; }) { prove 1 == 2; }` is verified with 0 of 0 obligations. LANGUAGE_SPEC.md only
   speaks of code after a statement, and the claim is never reached, so this is no soundness bug.
5. **One side of a split remembered that the other needed no better bound of a factor** (observed), so the order of the sides
   decided whether there was a proof. Fixed. Test: "a bound of a factor on the second side of a split".
6. Small: SOUNDNESS.md left out half of what `source_run` says now, SOURCE.md didn't name `source_claims`, and the smallest program
   for `isqrt` in BENCHMARKS.md verifies since the new search. All corrected. `enums/oracle.py` reported every program
   with unreachable code as a disagreement. It skips them now.

## Checked

| What | How | Result |
|---|---|---|
| Definitions and statements | Read: `runWith`, `judge`, `admits`, `approves`, `rounds`, `source_claims`, `source_sound`, `source_total`, `source_run`, `Prog.check`, `Fn.obs`. Not the proof scripts | Nothing vacuous found |
| `mulcong` | Read the rule in `Lemma.form`, the reader, the Rust writer and CORE.md. 11 kinds of right and wrong certificates through `trothck refute` | They agree, ill-formed ones are refused |
| `live` | `live.py`: 617 programs with 102,576 obligations, against a generator that keeps everything | Same goals. Every hypothesis left out is about a variable that nothing left mentions |
| False claims | `joins/fuzz.py` with 2,389 false claims for the fixed search and about as many before; `enums/oracle.py prove` with 600 seeds | None accepted |
| Lost proofs | `joins/fuzz.py` with 1,650 true claims, the fixed search against `5e657b1` | None lost, 22 gained. Long rows of `if`s do lose some, see 2 |
| Interpreters | `oracle.py run` with 2,000 seeds, `differential.rs` with 20,000 programs, `claims.rs` with 1,600 | No disagreement |
| `unreachable-code` rejects only code that can't run | `unreachable.py`: an `assert false` in front of what was rejected, in 663 of 6,500 random programs, 12,888 runs | Never reached |
| `Rat` and `Simplex` | `simplex_dump.rs` and `simplex.py`: 400,000 triples of numbers and 40,000 sequences against exact arithmetic | No wrong answer. 1,277 sums, differences and quotients overflow though the result fits, which can only lose a proof |

## Planted bugs

`planted.py` plants 53 bugs, 48 in the reviewed code and 5 that undo the fixes, one at a time. [planted.txt](planted.txt) says what
noticed each. The first run already had this review's tests for the findings above, and 15 of the 48 got past it, so the tests
of the reviewed commit miss at least those. More tests from this review catch 11 of them, all with
`variables_that_are_read_later`, `counts_only_what_was_accepted`, a program more in `contracts_that_say_nothing_are_noticed`, and
"a lower bound of a factor". The other four can only lose proofs:

- `fill-forgets-length`: the lowering copies the length first, so no source program shows it (inferred from the lowering).
- `quotient-without-lemma`, `fraction-ends-search`: no difference on 2,150 true claims of `fuzz.py` and 14 programs written for it.
  Either the code isn't needed or a program that needs it is missing.
- `double-negation`: `fuzz.py` takes about twice as long, and one of 2,150 claims isn't proved.

## Not checked

- The proof scripts, beyond that they build and pass `formal/audit.sh`.
- The timings of the whole benchmark after the fixes. BENCHMARKS.md has those from before.
- Why `claims.rs` with 6,000 programs needs more memory now: it was stopped at 7 GB, and `5e657b1` finished within the same limit,
  with 5 GB in its largest process. **Open.** One program, seed 5461, takes more than 5.5 GB with both versions. Seeds 4,400 to
  6,000 alone don't show a program that got worse, and 1,600 to 4,400 weren't compared.
- Whether a variable that is read only by dead code or a contract of a callee makes `live` too careful. That only costs size.

## Scripts

From the root, after `lake build` and `cargo build --release`, under `tools/limit.py`. `NAME=TROTH:TROTHCK` is as in
[joins](../joins/README.md).

| File | What it does |
|---|---|
| `planted.py COPY [NAME..]` | Plants bugs in a built copy of the repository and lists the tests that fail |
| `live.py` | Compares obligations with those of a generator that keeps everything |
| `rows.py` | Times rows of `if`s before a product |
| `unreachable.py` | Looks for code that is rejected although it can run |
| `simplex_dump.rs`, `simplex.py` | Checks the arithmetic of the search. The first goes into the tests of `simplex.rs` in a copy |

## After the review

Written by the author of the reviewed code, when both were merged. The search now runs without looking at factors first, and
only looks at them if that fails and there were products. Rows of 44 `if`s before a product are proved with it, in 0.5 s, so the
open part of finding 2 is closed. **The limit of two derived bounds did lose a proof**: `isqrt` with the midpoint and the square
written in the loop needs more than 12, one for each time that the range is halved. The limit is 64 now, and
`bounds_of_factors` has that program. On 947 random claims, 450 of them true, limits of 16 and of a million prove the same.
