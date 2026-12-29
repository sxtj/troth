# Benchmarks

Measured on 2026-12-28 on an Apple M3 Pro (11 cores, 18 GB) with macOS 26.6.2, Rust 1.90.0 (release build) and Lean
4.37.1. Repeat with

```sh
cargo run --release -p troth --example bench -- examples/*.troth
```

Each number is the median of 20 rounds in milliseconds, with the maximum in parentheses. Other programs were open, with a
load average of about 5.

- **Compile**: parse, check types, and print the source tree.
- **vcgen** and **Check**: one run of `trothck` each, including the lowering. Starting the process and exchanging files is part of it, about
  3 ms.
- **Search**: finds the certificates, on one thread. `troth prove` uses all cores.

## Examples

| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |
|---|---|---|---|---|---|---|---|
| array_ops | 120 | 72 | 0.3 (0.5) | 6.1 (6.4) | 7.1 (7.7) | 5.3 (5.6) | 15487 |
| binary_search | 41 | 30 | 0.1 (0.2) | 5.4 (5.8) | 3.7 (3.9) | 4.1 (4.5) | 5714 |
| bounded | 61 | 39 | 0.2 (0.2) | 4.6 (4.9) | 1.2 (1.3) | 4.0 (4.1) | 4467 |
| ledger | 48 | 31 | 0.2 (0.2) | 4.6 (4.8) | 2.9 (3.1) | 4.1 (4.5) | 6327 |
| prefix_sums | 46 | 39 | 0.2 (0.2) | 5.3 (5.4) | 6.2 (6.2) | 4.4 (4.7) | 9209 |
| ring_buffer | 81 | 56 | 0.3 (0.3) | 15.5 (16.0) | 137.1 (141.5) | 5.8 (6.0) | 10830 |
| sort | 52 | 45 | 0.1 (0.2) | 5.5 (5.7) | 6.1 (6.2) | 4.5 (4.7) | 8354 |

`troth prove` from start to end, including 300 sample runs for each function and the start of `trothck` for each step. Medians
of 11 runs, with the maximum in parentheses, measured separately on the same computer with a load average of about 12:

| Program | Time, ms |
|---|---|
| array_ops | 50 (59) |
| binary_search | 33 (34) |
| bounded | 38 (39) |
| ledger | 35 (36) |
| orders | 208 (212) |
| prefix_sums | 46 (47) |
| ring_buffer | 247 (248) |
| sort | 42 (43) |

The slowest search is `ring_buffer`. Most of it is one `assert` in its `main`, which creates its own buffer.

## Branches in a row

Branches join after an `if` ([decision 8](docs/decisions/0008-branches-join.md)), so the obligations grow with the
number of `if`s:

| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |
|---|---|---|---|---|---|---|---|
| 2 `if`s in a row | 7 | 4 | 0.1 (0.2) | 3.1 (3.6) | 0.1 (0.2) | 3.2 (3.8) | 314 |
| 4 `if`s in a row | 9 | 8 | 0.1 (0.1) | 3.6 (4.3) | 0.3 (0.3) | 3.4 (3.7) | 965 |
| 6 `if`s in a row | 11 | 12 | 0.1 (0.1) | 4.0 (5.7) | 0.5 (0.7) | 3.5 (4.0) | 1952 |
| 8 `if`s in a row | 13 | 16 | 0.1 (0.2) | 4.9 (5.4) | 0.9 (1.2) | 3.8 (4.1) | 3331 |
| 10 `if`s in a row | 15 | 20 | 0.1 (0.2) | 5.9 (6.2) | 1.4 (1.5) | 4.0 (4.7) | 5158 |
| 20 `if`s in a row | 25 | 40 | 0.2 (0.2) | 14.7 (15.5) | 5.9 (6.2) | 7.7 (8.6) | 23595 |
| 40 `if`s in a row | 45 | 80 | 0.3 (0.4) | 48.5 (50.8) | 27.7 (29.0) | 27.5 (28.4) | 137185 |

Before branches were joined, 10 `if`s gave 2,046 obligations and took 494 ms in vcgen and 99 ms in the search. The text of
the hypotheses still grows with the square of the number of `if`s, and the certificates a little faster.

What an obligation costs is another matter. These programs aren't in the repository. "Before" has the same search and
the old generator:

| Program | Obligations before | Search before | Obligations | Search |
|---|---|---|---|---|
| The largest of 10 numbers, with 10 `if`s | 2047 | 300.3 | 11 | 1.7 |
| Sort three elements with three swaps, in two versions | 132 | 20.3 | 42 | 15.0 |
| Partition an array | 33 | 1.2 | 25 | 4.0 |
| A chain of 30 `else if`s | 93 | 0.6 | 3 | 18.0 |
| Two chains of 5 `else if`s that add to one variable | 99 | 1.0 | 19 | 14.2 |
| Limit each element of an array, with 5 `if`s | 190 | 31.2 | 14 | 33.4 |
| The same with 6 | 382 | 94.2 | 16 | 106.6 |

The last one verifies with 7 `if`s but not with 8, where the search gives up, while the old generator got to at least 10.
With a `prove` after each `if` that says what holds so far, 30 verify. Two chains of 30 `else if`s verified before too.
Now the search gives up on the postcondition, unless there is a `prove` with a bound between the chains.

## What isn't measured

- Compiled code: there is no native backend.
- Memory use, and larger programs. The examples have between 41 and 120 lines.
- Other verifiers. Nothing here says that Troth is faster or slower than any of them.
