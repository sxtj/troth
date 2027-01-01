# Benchmarks

Measured on 2026-12-28 on an Apple M3 Pro (11 cores, 18 GB) with macOS 26.6.2, Rust 1.90.0 (release build) and Lean
4.37.1. Other jobs ran on the computer the whole time, with a load average between 4 and 16, so compare numbers only
within one job. Every line of [benchmarks/results/](benchmarks/results/) says what it was measured with.

- **E**, measured on 2026-12-29 at commit 9a5cdc5, is D with the condition that no index in a contract is out of bounds. It is compared
  with D [below](#from-d-to-e).
- **D**, measured on 2026-12-29 at commit fa07c1d, is C with what the reviews changed. Every program that C has takes within 8 % of the time
  that it took in C, except `limit-each-8`, which gave up there and verifies now. So the tables weren't made again.
- **C** is commit 03f8d35: also without variables that nothing reads, with a changed search, `&mut` parameters, and a faster
  reader for obligations. The two tables of programs are from C, the growth tables from B unless they say otherwise.
- **B** is the compiler and checker of 558b6c4 (enums, branches that join) with these tools. The table of examples and
  realistic programs was measured at commit 69a58f2, the rest at 3b0f550. Its numbers are in the results files and in the
  comparisons below.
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

## Examples and realistic programs, C

The first nine are in `examples/`, the rest in [benchmarks/programs/](benchmarks/programs/). All verify. `frontend/` came later and isn't in these
tables, and neither is `examples/merge_sort.troth`: 111 obligations, 0.28 s. `frontend/lexer.troth` has 3,616 obligations and takes 1.4 s, `frontend/parser.troth` 11,701 and 7.1 s ([2.8 and 13.3 s](research/LOG.md#22-what-makes-large-proofs-slow) until 2026-12-30).
The search is newer there than in the tables, which weren't measured again. `examples/loops/matching.troth` isn't in them either: 1,345 obligations, 2.4 s (11 s of CPU) and 147 MB. Since it uses arrays of structs, it has 1,332, and took 2.4 s (9.6 s of CPU) and 118 MB (medians of 7 runs). With contracts about its text, since 2026-12-31, it has 2,208 and takes about 5 s (34 s of CPU).

The times in the [README](README.md#performance-so-far) are newer: `troth prove` alone, on 2026-12-31 at commit ca7894c, 15 runs of each example and 3 of the three larger programs, with other programs open and a load average of 9 to 10. `ring_buffer` is faster than in the table below, 0.11 s instead of 0.16. Nobody has measured why.

| Program | Obl. | vcgen | Search | Check | `troth prove` | Obl., kB | Cert., kB | Peak, MB: trothck / search | Rounds |
|---|---|---|---|---|---|---|---|---|---|
| array_ops | 72 | 4.8 | 7.8 | 5.1 | 36 | 46 | 16 | 6 / 5 | 7 |
| binary_search | 30 | 4.4 | 4.2 | 4.0 | 22 | 32 | 5.9 | 5 / 4 | 7 |
| bounded | 39 | 4.2 | 1.5 | 4.0 | 27 | 26 | 4.5 | 5 / 4 | 7 |
| buffer | 58 | 4.9 | 2.5 | 4.0 | 25 | 52 | 4.9 | 5 / 5 | 7 |
| ledger | 31 | 4.1 | 3.4 | 4.1 | 24 | 26 | 6.5 | 5 / 4 | 7 |
| orders | 63 | 19 | 41 | 11 | 77 | 557 | 46 | 7 / 21 | 3 |
| prefix_sums | 39 | 4.4 | 6.8 | 4.3 | 24 | 33 | 9.4 | 5 / 5 | 7 |
| ring_buffer | 56 | 8.4 | 137 | 5.5 | 156 | 140 | 11 | 5 / 11 | 3 |
| sort | 45 | 4.5 | 6.8 | 4.4 | 25 | 46 | 8.5 | 5 / 5 | 7 |
| compact | 50 | 5.3 | 225 | 5.4 | 121 | 72 | 17 | 6 / 8 | 3 |
| connection | 59 | 11 | 46 | 8.5 | 59 | 287 | 36 | 6 / 13 | 3 |
| fletcher | 39 | 4.8 | 6.2 | 4.0 | 23 | 36 | 7.0 | 5 / 4 | 7 |
| insertion_sort | 42 | 4.6 | 6.2 | 4.3 | 24 | 47 | 7.7 | 5 / 4 | 7 |
| integers | 57 | 4.7 | 6.2 | 4.5 | 37 | 46 | 9.8 | 5 / 5 | 7 |
| records | 45 | 4.9 | 2.2 | 3.9 | 23 | 53 | 4.0 | 5 / 4 | 7 |
| stack | 61 | 5.3 | 4.4 | 4.2 | 32 | 69 | 5.4 | 5 / 5 | 7 |

### What the realistic programs don't prove

| Program | Missing | Why |
|---|---|---|
| integers | The result of `gcd` divides both numbers and is the greatest that does | Dividing by a variable needs `exists`, and the invariant gets no proof |
| fletcher | The result is the Fletcher-16 sum | No recursive definitions in specifications |
| records | Where the records start, and that each before an error is well formed | The same |
| compact | The kept elements are in their old order, and as many of each value | No sequences, and nothing counts |
| connection | No `Close` between the `Listen`, `Syn` and `Ack` of a connection, or after them | Not tried. That the three came in this order is proved |
| stack | The stack as a sequence | No sequences; the contracts speak of the array |

`isqrt` verifies over all of `u64`, since C also with the midpoint and the square written in the loop. On B that failed with "a
number was too large for the search" ([log](research/LOG.md), entry 6).

## Scaling and regression programs, C

`tools/scaling.py` writes them. The number is the size. The programs from `largest` on were rebuilt from the descriptions
of programs that were never committed, so their obligations differ from earlier versions of this document: 9 and 22 for
the two sorts (42 together before), 26 for partition (25), 14 for two chains of 5 (19) and 12 for five limits (14). Each
family has a false near miss, which `troth run` shows to be false. None verified: at the sizes above (5 for `limit-each`
and `two-chains`), B finds no proof for any.

| Program | Obl. | vcgen | Search | Check | `troth prove` | Obl., kB | Cert., kB | Peak, MB: trothck / search | Rounds |
|---|---|---|---|---|---|---|---|---|---|
| ifs-10 | 22 | 5.0 | 3.7 | 4.5 | 22 | 56 | 9.4 | 5 / 5 | 5 |
| nested-ifs-16 | 3 | 3.5 | 3.4 | 4.5 | 19 | 10 | 10 | 5 / 4 | 5 |
| match-arms-16 | 4 | 3.5 | 1.4 | 4.2 | 27 | 7.8 | 5.3 | 5 / 3 | 5 |
| match-wildcard-16 | 4 | 3.4 | 0.8 | 3.7 | 24 | 5.4 | 3.1 | 5 / 3 | 5 |
| matches-8 | 22 | 4.8 | 3.6 | 4.8 | 22 | 50 | 11 | 5 / 5 | 5 |
| array-50 | 52 | 5.5 | 75 | 5.8 | 94 | 64 | 23 | 6 / 9 | 3 |
| calls-32 | 126 | 4.5 | 0.9 | 4.6 | 108 | 33 | 4.4 | 5 / 4 | 5 |
| recursion-16 | 80 | 4.3 | 2.0 | 4.4 | 317 | 27 | 8.9 | 5 / 4 | 5 |
| nested-loops-4 | 29 | 3.7 | 0.6 | 3.4 | 29 | 25 | 0.7 | 5 / 3 | 5 |
| loops-8 | 65 | 5.3 | 2.1 | 4.0 | 29 | 69 | 2.7 | 5 / 5 | 5 |
| clauses-32 | 33 | 4.4 | 0.9 | 3.3 | 19 | 40 | 0.7 | 5 / 4 | 5 |
| quantifiers-4 | 1 | 3.0 | 0.3 | 3.1 | 16 | 0.4 | 0.3 | 5 / 2 | 5 |
| functions-32 | 96 | 4.9 | 1.5 | 4.9 | 54 | 40 | 8.4 | 5 / 4 | 5 |
| fields-16 | 81 | 11 | 5.7 | 5.1 | 40 | 267 | 4.8 | 6 / 9 | 5 |
| largest-10 | 11 | 3.9 | 9.3 | 6.0 | 28 | 28 | 26 | 6 / 4 | 5 |
| sort3-values-3 | 9 | 3.5 | 2.4 | 3.9 | 19 | 15 | 8.0 | 5 / 3 | 5 |
| sort3-array-3 | 22 | 3.8 | 9.8 | 4.7 | 24 | 22 | 20 | 6 / 4 | 5 |
| partition-1 | 26 | 3.7 | 4.8 | 4.0 | 21 | 25 | 7.3 | 5 / 4 | 5 |
| else-ifs-30 | 3 | 3.7 | 17 | 12 | 34 | 16 | 54 | 7 / 8 | 5 |
| two-chains-5 | 14 | 3.7 | 5.7 | 5.3 | 22 | 18 | 18 | 6 / 4 | 5 |
| two-chains-30 | 64 | 14 | 617 | 347 | 779 | 326 | 1,324 | 63 / 37 | 3 |
| limit-each-5 | 12 | 3.4 | 38 | 7.2 | 59 | 11 | 41 | 6 / 5 | 3 |
| limit-each-6 | 14 | 3.5 | 117 | 13 | 143 | 15 | 94 | 9 / 7 | 3 |
| limit-each-7 | 16 | 3.6 | 309 | 26 | 349 | 20 | 197 | 13 / 9 | 3 |
| limit-each-8 (gave up) | 18 | 3.8 | 599 | 4.6 | 624 | 25 | 15 | 5 / 9 | 3 |

## From B to C

Programs where a time in ms differs by more than a quarter and 1.5 ms. The obligations and outcomes are the same for all.

| Program | vcgen | Search | Check | `troth prove` |
|---|---|---|---|---|
| orders | 97 → 19 | 49 → 41 | 13 → 11 | 158 → 77 |
| ring_buffer | 16 → 8.4 | 134 → 137 | 5.8 → 5.5 | 160 → 156 |
| compact | 8.1 → 5.3 | 210 → 225 | 5.3 → 5.4 | 117 → 121 |
| connection | 61 → 11 | 65 → 46 | 10 → 8.5 | 114 → 59 |
| integers | 6.3 → 4.7 | 10 → 6.2 | 4.6 → 4.5 | 41 → 37 |
| array-50 | 71 → 5.5 | 115 → 75 | 6.2 → 5.8 | 180 → 94 |
| else-ifs-30 | 13 → 3.7 | 16 → 17 | 12 → 12 | 43 → 34 |
| fields-16 | 18 → 11 | 5.4 → 5.7 | 5.1 → 5.1 | 52 → 40 |
| ifs-10 | 6.9 → 5.0 | 3.4 → 3.7 | 4.7 → 4.5 | 23 → 22 |
| match-arms-16 | 6.3 → 3.5 | 4.5 → 1.4 | 5.0 → 4.2 | 40 → 27 |
| match-wildcard-16 | 4.9 → 3.4 | 2.4 → 0.8 | 4.1 → 3.7 | 31 → 24 |
| matches-8 | 7.3 → 4.8 | 3.8 → 3.6 | 5.1 → 4.8 | 26 → 22 |
| nested-ifs-16 | 6.5 → 3.5 | 3.2 → 3.4 | 4.7 → 4.5 | 22 → 19 |
| sort3-array-3 | 5.3 → 3.8 | 10 → 9.8 | 4.9 → 4.7 | 26 → 24 |
| two-chains-30 | 225 → 14 | 612 → 617 | 346 → 347 | 986 → 779 |
| two-chains-5 | 5.6 → 3.7 | 5.5 → 5.7 | 5.1 → 5.3 | 24 → 22 |

The gain in vcgen comes from reading the obligations, where every list was first formatted into an error message that nobody saw.
Obligations of functions with enums are also smaller. `limit-each-8` still gives up, but no longer with the later step limit, see [Growth](#growth).

## From D to E

What it costs that every index in a contract has to be inside of its array ([decision 13](docs/decisions/0013-indices-in-contracts.md)). The
search for D was measured again with 5 rounds, a minute before E but in another job. `troth prove` for D is from its results file. No contract was changed, and all verify.

| Program | Obligations | Search | `troth prove` |
|---|---|---|---|
| array_ops | 72 → 100 | 7.8 → 12 | 37 → 42 |
| binary_search | 30 → 39 | 4.3 → 5.9 | 23 → 24 |
| bounded | 39 → 39 | 1.5 → 1.5 | 27 → 27 |
| buffer | 58 → 70 | 2.5 → 4.5 | 25 → 28 |
| ledger | 31 → 60 | 3.4 → 5.1 | 24 → 28 |
| orders | 63 → 69 | 41 → 45 | 76 → 78 |
| prefix_sums | 39 → 58 | 6.8 → 8.3 | 24 → 27 |
| ring_buffer | 56 → 66 | 137 → 147 | 156 → 165 |
| sort | 45 → 53 | 6.8 → 12 | 25 → 29 |
| compact | 50 → 75 | 226 → 424 | 121 → 244 |
| connection | 59 → 76 | 46 → 73 | 59 → 81 |
| fletcher | 39 → 45 | 6.2 → 7.1 | 24 → 24 |
| insertion_sort | 42 → 48 | 6.2 → 15 | 24 → 31 |
| integers | 57 → 57 | 6.2 → 6.2 | 37 → 37 |
| records | 45 → 65 | 2.2 → 3.5 | 22 → 25 |
| stack | 61 → 73 | 4.4 → 6.9 | 32 → 35 |

Together 786 → 993 obligations. The search takes 1.0 to 2.5 times as long, 1.5 times in the middle case. The peak memory stays at 11 MB or less.
Since [decision 14](docs/decisions/0014-elements-as-mutable-arguments.md), `array_ops` swaps with `&mut a[i]` and has 103 obligations.
14 scaling programs, one round each, have the same outcomes as before, among them `largest-24`, which gives up. The
largest differences of the search are 0.3 → 0.6 ms for `quantifiers-4` and 4.8 → 5.7 ms for `partition-1`.

## A against B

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
**Two of these are worse at larger sizes, also in D.** A verifies `limit-each-10` in 1.2 s, and D gives up on 9 and 10 after 2.5 s. For
190 `else if`s A takes 95 ms and D 1.5 s. A case for each path is simple for the search, and one obligation about all of them isn't.
Why wasn't measured: the search changed too. `limit-each-8` verifies on A and not on B, so its smaller check time and
certificates on B are those of a failure.

## Native code

First times of `troth build`, on 2026-12-29 on the same computer, with `rustc` 1.90. Repeat them with `benchmarks/native/measure.py`, which has the
median of 5 runs, and of 3 for the examples. The Rust programs do the same by hand, compiled with `-O` and overflow checks.

| Program | Input | Native | Rust | Input | `troth run` | Native |
|---|---|---|---|---|---|---|
| [primes](benchmarks/native/primes.troth), a sieve | 50,000,000 | 0.32 s | 0.31 s | 9,000 | 9 ms | 2.2 ms |
| [sort](benchmarks/native/sort.troth), a call for each of 200 million swaps | 20,000 | 0.07 s | 0.07 s | 300 | 34 ms | 2.3 ms |
| [calls](benchmarks/native/calls.troth), recursion | 40 | 0.57 s | 0.40 s | 20 | 10 ms | 2.2 ms |
| [search](benchmarks/native/search.troth), calls that read an array of 10,000 | 20,000,000 | 0.33 s | 0.28 s | 300 | 6 ms | 2.2 ms |

All checks are in these programs. Until arrays had one owner, `primes` took 0.57 s and `sort` 0.68 s, and a program that copies its array anywhere still takes that long: one `let first = a;`
that is read at the end makes it 0.60 s and 0.69 s. `troth build` prints a note for each such place. Without the look at the stack, `calls` took
0.47 s in a trial. The small inputs mostly measure how long a program takes to start.

The [matching engine](examples/loops/matching.troth) answers 1,000,000 lines, 9 MB, in 0.16 s if 100 orders can wait on each side, in 0.39 s with 1,000 and in 2.7 s with 10,000 (medians of 5 runs on 2026-12-30, input from
[orders.py](benchmarks/native/orders.py)). It keeps its orders in sorted arrays, so an order that comes or goes in the middle moves all better ones. The answers go to `/dev/null`, and the program takes 3 MB. There is no version by hand to compare with.
Since it uses arrays of structs, it writes the same and takes as long: 0.16 s, 0.39 s and 2.6 s, where the version before took 0.16 s, 0.39 s and 2.7 s in the same minute.
Most lines were orders near the same price, and 3 of 10 were cancellations, most of orders that were gone. Other orders give other times.

`troth build` takes 0.37 to 0.55 s for seven examples, and `troth prove` 0.03 to 0.20 s of that. A program has 0.4 MB. `bounded` and `ledger` are
refused, because their `main` has `requires`.

## The JSON parser

[examples/json](docs/design/JSON.md), five files, 2,684 obligations. Release build, Apple M3 Pro, 2027-01-01, medians of 3 runs, with other programs open. To repeat it: `python3 tools/limit.py --seconds 900 5 python3 benchmarks/json_parser.py`.

| | Seconds | Processor seconds | Memory of the largest process |
|---|---|---|---|
| `troth prove` | 26.3 | 165 | 732 MB |
| The same program again, with [`TROTH_CACHE`](docs/GUIDE.md#proofs-from-the-last-run) | 4.9 | 15 | 388 MB |
| After one more call in `parse`, with the certificates from before | 4.9 | 15 | 391 MB |
| `trothck check` alone, with the certificates | 1.2 | 1.2 | 237 MB |
| `troth build` | 31.1 | 179 | 907 MB |
| The same program again, with `TROTH_CACHE` | 8.3 | 25 | 516 MB |

It is the slowest program here, by far: the [parser of Troth](frontend/parser.troth) has 11,701 obligations and took 6.7 s in the same hour. The search takes about 80 % of the time, and ten obligations half of that ([more](docs/design/PROOF_CACHE.md)). `troth build` proves the program twice, the second time for the loop around `step`, with the certificates of the first time. Before it did that, it took 48.7 s. After a large change of contracts, the cache [saves little](research/LOG.md#28-which-certificates-still-fit-after-an-edit).

The native program, on texts that [the script](benchmarks/json_parser.py) makes. Python's `json` and `jq` are there for the order of magnitude only. They make values, and it doesn't.

| Text | Program | Seconds | MB a second | Memory |
|---|---|---|---|---|
| Records, 8.8 MB | native | 0.12 | 75 | 212 MB |
| | Python's `json` | 0.33 | 27 | 64 MB |
| | `jq -c .` | 0.31 | 29 | 91 MB |
| Records, 44.3 MB | native | 0.49 | 90 | 878 MB |
| | Python's `json` | 1.60 | 28 | 267 MB |
| | `jq -c .` | 1.44 | 31 | 447 MB |
| 1,000,000 brackets, 1 MB | native | 0.07 | 14 | 93 MB |

It needs 20 to 31 bytes of memory for each byte of such a text, and up to 170 if every byte is a token, because it keeps them all. With the 4 GB that a native program allows its arrays, 150 MB of records work, and 200 MB end with exit code 3 and without an answer (one run each). `troth serve` needs 26.8 s for 4.5 kB, 30.2 s for 8.8 kB and 45.7 s for 17.6 kB (one run each). 25 s of that are the proof, so the rest is 2, 5 and 21 s: with twice the text, it grows more than four times in the last step. Arrays are lists there.

## Growth

Each family grows until a step takes over 5 s or 1 GB, the compiler rejects it, or two sizes in a row don't verify. "Time"
is front end, vcgen, search and check, with `troth prove` in parentheses, at the largest size that verified. The ratios are
between that time and the ones at the sizes before. "Gave up" means that the search ran out of steps. All tables here are from before
the limit went from 20 to 100 million steps. With that, `limit-each-8`, 96 `if`s and 96 `match`es verify in about a second, and with a
billion steps also `limit-each-10` (6.5 s, 100 MB) and `largest-24` (2.7 s, 190 MB).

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

On C, only these families were measured again:

| Family, C | Largest verified | Time | Sizes, ratios | Then |
|---|---|---|---|---|
| `if`s in a row | 64 | 0.39 s (0.29) | 32, 48, 64: ×3.3, ×2.5, ×2.1 | 96: gave up on the postcondition |
| nested `if`s | 96 | 0.16 s (0.11) | 48, 64, 96: ×1.9, ×1.6, ×2.2 | 128: rejected, `nesting-too-deep` |
| `match` with n arms | 192 | 1.1 s (6.5) | 96, 128, 192: ×2.7, ×2.2, ×3.2 | stopped: `troth prove` over 5 s |
| the same with `_` | 192 | 0.41 s (2.5) | 96, 128, 192: ×2.3, ×2.0, ×3.0 | 256: rejected, `type-too-large` |
| `match`es in a row | 64 | 0.52 s (0.40) | 32, 48, 64: ×1.8, ×2.4, ×2.0 | 96: gave up |
| limit each element | 7 | 0.34 s (0.35) | 5, 6, 7: ×2.3, ×2.7, ×2.5 | 8: gave up |

| Family, A | Largest verified | Time | Sizes, ratios | Then |
|---|---|---|---|---|
| `if`s in a row | 8 | 0.24 s | 4, 8: ×1.6, ×19.7 | 16: over 1.5 GB in the vcgen step |
| largest of n numbers | 10 | 0.80 s | 8, 10: ×14.7, ×6.1 | 16: over 1.5 GB in the vcgen step |
| chain of `else if`s | 190 | 99 ms | 100, 150, 190: ×1.5, ×1.9, ×1.5 | end of the sizes |
| two such chains | 30 | 0.21 s | 20, 25, 30: ×1.6, ×1.7, ×1.5 | end of the sizes |
| limit each element | 10 | 3.6 s | 7, 8, 10: ×2.6, ×2.6, ×6.8 | 12: search over the time for a round |

The vcgen step is both `trothck` and reading what it prints. At size 10 of `ifs` on A, `trothck` takes 8 MB and the
`bench` process, which reads the obligations and searches, 241 MB. Which one fills the memory at size 16 wasn't measured.

Where many functions call each other, `troth prove` takes far longer than the steps together. Measured later for the chain of
256 calls: 6.2 of 6.3 s are the sample runs. 300 runs of each of 256 functions make about 10 million calls.

Two chains of 30 `else if`s verify here, and did not before with a program that wasn't committed. Also from those earlier
programs, not measured again: with a `prove` after each `if` that says what holds so far, 30 limits verify.

## What isn't measured

- Native code for larger programs, its memory, and what each check in it costs.
- Other verifiers. Nothing here says that Troth is faster or slower than any of them.
- A computer with nothing else running, and another computer or operating system.
- The memory of `troth prove` alone, apart from the six programs above.
- `troth mutate`, and failing programs apart from the near misses, which differ in one claim.
