# Benchmarks

Measured on 2026-12-28 on an Apple M3 Pro (11 cores, 18 GB) with macOS 26.6.2, Rust 1.90.0 (release build) and Lean
4.37.1. Other jobs ran on the computer the whole time, with a load average between 4 and 16, so compare numbers only
within one job. Every line of [benchmarks/results/](benchmarks/results/) says what it was measured with.

- **B** is the compiler and checker of 558b6c4 (enums, branches that join) with these tools. The table of examples and
  realistic programs was measured at commit 69a58f2, the rest at 3b0f550.
- **A** is commit 3f8a674, the old generator without enums, with the same `bench.rs` and the same program files. The
  search changed between A and B too, so a difference can come from either.

## How to repeat

```sh
export PATH="$HOME/.elan/bin:$PATH"
(cd formal && python3 ../tools/limit.py 9 lake build)
python3 tools/limit.py 4 cargo build --release -p troth --bin troth --example bench
python3 tools/scaling.py gen target/scaling ifs:10 nested-ifs:16 match-arms:16 match-wildcard:16 matches:8 array:50 \
    calls:32 recursion:16 nested-loops:4 loops:8 clauses:32 quantifiers:4 functions:32 fields:16 largest:10 \
    sort3-values:3 sort3-array:3 partition:1 else-ifs:30 two-chains:5,30 limit-each:5,6,7,8
python3 tools/limit.py --seconds 180 4 python3 tools/scaling.py falsify target/release/troth target/scaling/*-false.troth
python3 tools/limit.py --seconds 180 4 target/release/examples/bench --rounds 7 --gb 1.5 --json target/tables.jsonl \
    examples/*.troth benchmarks/programs/*.troth
python3 tools/limit.py --seconds 180 4 python3 tools/scaling.py grow target/release/examples/bench target/grow \
    $PWD/target/growth.jsonl ifs nested-ifs match-arms match-wildcard
```

The scaling programs go to the same `bench` command, a few at a time so that no job takes much more than a minute. Without
family names, `grow` takes all of them, which is several jobs' worth. For A, make a worktree at 3f8a674, copy
`crates/troth/examples/bench.rs` into it, build there, and run its `bench` on the same files by absolute path.

## What the numbers are

Times are medians in ms; the minimum and maximum are in the results files. Within a job, the maximum of a step that
takes over 2 ms is 1.02 times its median in the middle case and 1.07 times at the 90th percentile. The first launch of a
new binary takes about 0.2 s more. A program gets 7 rounds if one takes under 50 ms, 3 if under 3 s, and 1 otherwise. One
round may take 30 s (20 s in `grow`) and 1.5 GB.

- **vcgen** and **Check**: one run of `trothck` each. Both include lowering, starting the process and exchanging files,
  about 3 ms, so the columns don't add up. **vcgen** also includes reading the printed obligations.
- **Search**: finds the certificates, on one thread.
- **`troth prove`**: the command from start to end: all cores, 300 sample runs for each function and the check for
  contracts that say nothing.
- **Peak**: of `trothck` (vcgen or check, the larger), and of the process that runs the search, which also holds the
  front end and the obligations. macOS only. The memory in the growth tables is something else: see there.
- Left out here: the front end takes 0.1 to 0.5 ms, `trothck core` (lowering alone) 3.2 to 4.5 ms, and the source tree is
  at most 17 kB.

## Examples and realistic programs, B

The first eight are in `examples/`, the rest in [benchmarks/programs/](benchmarks/programs/). All verify.

| Program | Obl. | vcgen | Search | Check | `troth prove` | Obl., kB | Cert., kB | Peak, MB: trothck / search | Rounds |
|---|---|---|---|---|---|---|---|---|---|
| array_ops | 72 | 6.1 | 7.5 | 4.9 | 37 | 46 | 15 | 5 / 4 | 7 |
| binary_search | 30 | 5.7 | 4.1 | 4.0 | 24 | 33 | 5.7 | 5 / 4 | 7 |
| bounded | 39 | 4.8 | 1.4 | 4.0 | 28 | 26 | 4.5 | 5 / 3 | 7 |
| ledger | 31 | 4.8 | 3.2 | 4.1 | 25 | 26 | 6.3 | 5 / 3 | 7 |
| orders | 63 | 97 | 49 | 13 | 158 | 719 | 47 | 7 / 25 | 3 |
| prefix_sums | 39 | 5.5 | 6.7 | 4.4 | 28 | 33 | 9.2 | 5 / 4 | 7 |
| ring_buffer | 56 | 16 | 134 | 5.8 | 160 | 140 | 11 | 5 / 11 | 3 |
| sort | 45 | 5.8 | 6.7 | 4.5 | 30 | 46 | 8.4 | 5 / 4 | 7 |
| compact | 50 | 8.1 | 210 | 5.3 | 117 | 72 | 17 | 6 / 7 | 3 |
| connection | 59 | 61 | 65 | 10 | 114 | 423 | 39 | 6 / 17 | 3 |
| fletcher | 39 | 6.2 | 6.0 | 4.2 | 29 | 36 | 7.0 | 5 / 4 | 7 |
| insertion_sort | 42 | 6.1 | 6.0 | 4.2 | 29 | 47 | 7.7 | 5 / 4 | 7 |
| integers | 57 | 6.3 | 10 | 4.6 | 41 | 46 | 10 | 5 / 4 | 7 |
| records | 45 | 6.2 | 2.1 | 4.1 | 24 | 53 | 4.0 | 5 / 4 | 7 |
| stack | 61 | 6.5 | 4.2 | 4.3 | 34 | 69 | 5.4 | 5 / 5 | 7 |

### What the realistic programs don't prove

| Program | Missing | Why |
|---|---|---|
| integers | `isqrt` with `mid * mid` written in the loop | The search gives up on the overflow check, "a number was too large for the search" |
| integers | The result of `gcd` divides both numbers and is the greatest that does | Dividing by a variable needs `exists`, and the invariant gets no proof |
| fletcher | The result is the Fletcher-16 sum | No recursive definitions in specifications |
| records | Where the records start, and that each before an error is well formed | The same |
| compact | The kept elements are in their old order, and as many of each value | No sequences, and nothing counts |
| connection | No `Close` between the `Listen`, `Syn` and `Ack` of a connection, or after them | Not tried. That the three came in this order is proved |
| stack | The stack as a sequence | No sequences; the contracts speak of the array |

`isqrt` verifies over all of `u64` when the midpoint and the square are functions of their own. The smallest program that
shows the problem doesn't verify, although `mid * mid` fits. With `hi <= 65536` it does:

```troth
fn f(lo: u64, hi: u64) -> u64 requires { lo < hi, hi <= 4294967296 } { let mid = lo + (hi - lo) / 2; mid * mid }
```

## Scaling and regression programs, B

`tools/scaling.py` writes them. The number is the size. The programs from `largest` on were rebuilt from the descriptions
of programs that were never committed, so their obligations differ from earlier versions of this document: 9 and 22 for
the two sorts (42 together before), 26 for partition (25), 14 for two chains of 5 (19) and 12 for five limits (14). Each
family has a false near miss, which `troth run` shows to be false. None verified: at the sizes above (5 for `limit-each`
and `two-chains`), B finds no proof for any.

| Program | Obl. | vcgen | Search | Check | `troth prove` | Obl., kB | Cert., kB | Peak, MB: trothck / search | Rounds |
|---|---|---|---|---|---|---|---|---|---|
| ifs-10 | 22 | 6.9 | 3.4 | 4.7 | 23 | 56 | 9.4 | 5 / 4 | 7 |
| nested-ifs-16 | 3 | 6.5 | 3.2 | 4.7 | 22 | 10 | 10 | 5 / 4 | 7 |
| match-arms-16 | 4 | 6.3 | 4.5 | 5.0 | 40 | 24 | 6.4 | 5 / 4 | 7 |
| match-wildcard-16 | 4 | 4.9 | 2.4 | 4.1 | 31 | 15 | 3.6 | 5 / 4 | 7 |
| matches-8 | 22 | 7.3 | 3.8 | 5.1 | 26 | 58 | 12 | 5 / 5 | 7 |
| array-50 | 52 | 71 | 115 | 6.2 | 180 | 321 | 23 | 6 / 16 | 3 |
| calls-32 | 126 | 5.0 | 0.8 | 4.4 | 108 | 33 | 4.4 | 5 / 3 | 7 |
| recursion-16 | 80 | 5.4 | 2.2 | 4.5 | 321 | 31 | 9.0 | 5 / 4 | 7 |
| nested-loops-4 | 29 | 4.0 | 0.5 | 3.3 | 29 | 25 | 0.7 | 5 / 3 | 7 |
| loops-8 | 65 | 6.6 | 1.9 | 3.9 | 31 | 69 | 2.7 | 5 / 4 | 7 |
| clauses-32 | 33 | 5.2 | 0.8 | 3.5 | 19 | 40 | 0.7 | 5 / 4 | 7 |
| quantifiers-4 | 1 | 3.0 | 0.2 | 3.1 | 16 | 0.4 | 0.3 | 5 / 2 | 7 |
| functions-32 | 96 | 5.8 | 1.4 | 4.9 | 55 | 40 | 8.4 | 5 / 4 | 7 |
| fields-16 | 81 | 18 | 5.4 | 5.1 | 52 | 267 | 4.8 | 5 / 9 | 7 |
| largest-10 | 11 | 4.7 | 8.8 | 6.2 | 29 | 28 | 26 | 6 / 4 | 7 |
| sort3-values-3 | 9 | 4.2 | 2.7 | 4.0 | 20 | 20 | 7.1 | 5 / 3 | 7 |
| sort3-array-3 | 22 | 5.3 | 10 | 4.9 | 26 | 29 | 20 | 6 / 4 | 7 |
| partition-1 | 26 | 4.8 | 4.5 | 3.9 | 22 | 27 | 7.4 | 5 / 4 | 7 |
| else-ifs-30 | 3 | 13 | 16 | 12 | 43 | 16 | 54 | 7 / 8 | 7 |
| two-chains-5 | 14 | 5.6 | 5.5 | 5.1 | 24 | 18 | 18 | 6 / 4 | 7 |
| two-chains-30 | 64 | 225 | 612 | 346 | 986 | 326 | 1,324 | 63 / 37 | 3 |
| limit-each-5 | 12 | 3.8 | 39 | 7.3 | 59 | 11 | 41 | 6 / 5 | 7 |
| limit-each-6 | 14 | 4.2 | 117 | 13 | 144 | 15 | 94 | 9 / 6 | 3 |
| limit-each-7 | 16 | 4.4 | 304 | 25 | 347 | 20 | 197 | 13 / 9 | 3 |
| limit-each-8 (gave up) | 18 | 4.8 | 597 | 4.8 | 622 | 25 | 15 | 5 / 9 | 3 |

## Against A

Programs where the number of obligations differs, or a time by more than a quarter and 1.5 ms. `orders`, `connection`,
`records` and the `match` families need enums, which A rejects.

| Program | Obligations | vcgen, ms | Search, ms | Check, ms | Certificates, kB | Outcome on A |
|---|---|---|---|---|---|---|
| array_ops | 77 → 72 | 6.2 → 6.1 | 9.4 → 7.5 | 5.2 → 4.9 | 17 → 15 | verified |
| binary_search | 35 → 30 | 5.9 → 5.7 | 3.3 → 4.1 | 3.9 → 4.0 | 4.9 → 5.7 | verified |
| bounded | 60 → 39 | 4.7 → 4.8 | 1.2 → 1.4 | 3.8 → 4.0 | 3.5 → 4.5 | verified |
| prefix_sums | 39 → 39 | 5.5 → 5.5 | 14 → 6.7 | 4.8 → 4.4 | 12 → 9.2 | verified |
| ring_buffer | 68 → 56 | 17 → 16 | 180 → 134 | 5.6 → 5.8 | 12 → 11 | verified |
| sort | 53 → 45 | 6.2 → 5.8 | 8.6 → 6.7 | 4.4 → 4.5 | 8.1 → 8.4 | verified |
| compact | 60 → 50 | 8.8 → 8.1 | 38 → 210 | 4.6 → 5.3 | 8.9 → 17 | verified |
| integers | 70 → 57 | 6.5 → 6.3 | 4.1 → 10 | 4.3 → 4.6 | 7.9 → 10 | verified |
| ifs-10 | 4,094 → 22 | 1,176 → 6.9 | 212 → 3.4 | 31 → 4.7 | 104 → 9.4 | verified |
| nested-ifs-16 | 51 → 3 | 3.9 → 6.5 | 0.4 → 3.2 | 3.3 → 4.7 | 1.0 → 10 | verified |
| recursion-16 | 96 → 80 | 4.8 → 5.4 | 0.9 → 2.2 | 4.1 → 4.5 | 5.0 → 9.0 | verified |
| functions-32 | 192 → 96 | 5.8 → 5.8 | 0.9 → 1.4 | 4.7 → 4.9 | 5.0 → 8.4 | verified |
| fields-16 | 113 → 81 | 14 → 18 | 3.6 → 5.4 | 4.7 → 5.1 | 2.1 → 4.8 | verified |
| largest-10 | 11,264 → 11 | 503 → 4.7 | 181 → 8.8 | 121 → 6.2 | 293 → 26 | verified |
| sort3-values-3 | 72 → 9 | 5.2 → 4.2 | 0.8 → 2.7 | 3.4 → 4.0 | 1.4 → 7.1 | verified |
| sort3-array-3 | 74 → 22 | 12 → 5.3 | 12 → 10 | 4.5 → 4.9 | 16 → 20 | verified |
| partition-1 | 34 → 26 | 4.7 → 4.8 | 1.5 → 4.5 | 3.6 → 3.9 | 3.5 → 7.4 | verified |
| else-ifs-30 | 93 → 3 | 5.3 → 13 | 1.1 → 16 | 3.6 → 12 | 2.7 → 54 | verified |
| two-chains-5 | 114 → 14 | 5.5 → 5.6 | 1.2 → 5.5 | 3.6 → 5.1 | 2.4 → 18 | verified |
| two-chains-30 | 2,914 → 64 | 141 → 225 | 48 → 612 | 23 → 346 | 62 → 1,324 | verified |
| limit-each-5 | 126 → 12 | 9.1 → 3.8 | 18 → 39 | 6.4 → 7.3 | 34 → 41 | verified |
| limit-each-6 | 254 → 14 | 18 → 4.2 | 50 → 117 | 11 → 13 | 83 → 94 | verified |
| limit-each-7 | 510 → 16 | 40 → 4.4 | 142 → 304 | 22 → 25 | 196 → 197 | verified |
| limit-each-8 (B gave up) | 1,022 → 18 | 92 → 4.8 | 394 → 597 | 47 → 4.8 | 457 → 15 | verified |

Joining branches turns the exponential cases into small ones: see `ifs-10` and `largest-10`. Where A could still manage
the paths, B is often slower, and its certificates often larger: `compact`, `else-ifs-30`, `two-chains-30`, `limit-each`.
Why wasn't measured: the search changed too. `limit-each-8` verifies on A and not on B, so its smaller check time and
certificates on B are those of a failure.

## Growth

Each family grows until a step takes over 5 s or 1 GB, the compiler rejects it, or two sizes in a row don't verify. "Time"
is front end, vcgen, search and check, with `troth prove` in parentheses, at the largest size that verified. The ratios are
between that time and the ones at the sizes before. "Gave up" means that the search ran out of steps.

Memory here, and in the growth results files, is that of a whole round: the `bench` process, which still holds the
obligations and certificates, together with `troth prove` and its `trothck`. `troth prove` alone was measured once for
the largest cases, with `python3 tools/limit.py --log FILE 3 target/release/troth prove PROGRAM`:

| Program | Whole round, MB | `troth prove` alone, MB |
|---|---|---|
| array literal of 150 | 470 | 250 |
| 190 `else if`s | 700 | 520 |
| 192 loops in a row | 1,290 | 650 |
| struct with 128 fields | 750 | 390 |
| struct with 192 fields | over 1,500 | 840 |
| 96 nested loops | over 1,500 | 1,480 |

| Family, B | Largest verified | Time | Sizes, ratios | Then |
|---|---|---|---|---|
| `if`s in a row | 64 | 0.43 s (0.34) | 32, 48, 64: ×3.3, ×2.4, ×2.0 | 96: gave up on the postcondition |
| nested `if`s | 96 | 0.27 s (0.22) | 48, 64, 96: ×2.0, ×1.7, ×2.3 | 128: rejected, `nesting-too-deep` |
| `match` with n arms | 96 | 0.65 s (1.8) | 48, 64, 96: ×2.3, ×2.0, ×2.7 | 128: gave up |
| the same with `_` | 96 | 0.27 s (0.95) | 48, 64, 96: ×2.1, ×1.8, ×2.6 | 128: gave up |
| `match`es in a row | 64 | 0.72 s (0.59) | 32, 48, 64: ×1.7, ×2.4, ×2.0 | 96: gave up |
| array literal | 150 | 8.0 s (6.4) | 50, 100, 150: ×6.2, ×9.9, ×4.2 | stopped: over 5 s |
| chain of calls | 256 | 41 ms (6.3 s) | 128, 192, 256: ×1.2, ×1.4, ×1.3 | stopped: `troth prove` over 5 s |
| cycle of recursive functions | 192 | 73 ms (5.1 s) | 96, 128, 192: ×1.4, ×1.3, ×1.4 | stopped: `troth prove` over 5 s |
| nested loops | 48 | 0.50 s (0.55) | 24, 32, 48: ×2.4, ×2.0, ×3.0 | 64: gave up on a measure. 96: the round over 1.5 GB |
| loops in a row | 192 | 2.1 s (1.7) | 96, 128, 192: ×2.2, ×1.8, ×2.3 | stopped: the round over 1 GB |
| clauses in a contract | 512 | 0.56 s (0.46) | 256, 384, 512: ×1.7, ×2.1, ×1.7 | end of the sizes |
| nested quantifiers | 192 | 69 ms (81 ms) | 96, 128, 192: ×1.6, ×1.6, ×2.4 | 256: rejected, `nesting-too-deep` |
| functions in a program | 512 | 0.10 s (0.70) | 256, 384, 512: ×1.3, ×1.4, ×1.3 | end of the sizes |
| struct fields | 128 | 1.5 s (2.1) | 64, 96, 128: ×1.8, ×2.3, ×1.9 | 192: verified in 3.8 s, the round over 1.5 GB |
| largest of n numbers | 16 | 0.12 s (0.12) | 8, 10, 16: ×1.7, ×1.5, ×6.0 | 24: gave up |
| chain of `else if`s | 190 | 2.4 s (2.0) | 100, 150, 190: ×1.9, ×2.6, ×1.9 | end of the sizes |
| two such chains | 30 | 1.2 s (0.98) | 20, 25, 30: ×1.9, ×1.9, ×1.7 | end of the sizes |
| limit each element | 7 | 0.33 s (0.35) | 5, 6, 7: ×2.3, ×2.7, ×2.5 | 8: gave up |

| Family, A | Largest verified | Time | Sizes, ratios | Then |
|---|---|---|---|---|
| `if`s in a row | 8 | 0.24 s | 4, 8: ×1.6, ×19.7 | 16: over 1.5 GB in the vcgen step |
| largest of n numbers | 10 | 0.80 s | 8, 10: ×14.7, ×6.1 | 16: over 1.5 GB in the vcgen step |
| chain of `else if`s | 190 | 99 ms | 100, 150, 190: ×1.5, ×1.9, ×1.5 | end of the sizes |
| two such chains | 30 | 0.21 s | 20, 25, 30: ×1.6, ×1.7, ×1.5 | end of the sizes |
| limit each element | 10 | 3.6 s | 7, 8, 10: ×2.6, ×2.6, ×6.8 | 12: search over the time for a round |

The vcgen step is both `trothck` and reading what it prints. At size 10 of `ifs` on A, `trothck` takes 8 MB and the
`bench` process, which reads the obligations and searches, 241 MB. Which one fills the memory at size 16 wasn't measured.

Where a program has many functions, `troth prove` takes far longer than the steps together. It does more than they do
(sample runs, the check for contracts that say nothing); which part costs what wasn't measured.

Two chains of 30 `else if`s verify here, and did not before with a program that wasn't committed. Also from those earlier
programs, not measured again: with a `prove` after each `if` that says what holds so far, 30 limits verify.

## What isn't measured

- Compiled code: there is no native backend.
- Other verifiers. Nothing here says that Troth is faster or slower than any of them.
- A computer with nothing else running, and another computer or operating system.
- The memory of `troth prove` alone, apart from the six programs above.
- Why the search gives up, or how far a larger step limit would get.
- `troth mutate`, and failing programs apart from the near misses, which differ in one claim.
