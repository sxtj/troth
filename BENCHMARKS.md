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
| array_ops | 120 | 77 | 0.2 (1.0) | 5.8 (13.7) | 8.6 (11.7) | 5.0 (6.7) | 17279 |
| binary_search | 41 | 35 | 0.1 (0.1) | 5.3 (5.5) | 2.8 (2.9) | 3.5 (3.8) | 4905 |
| bounded | 61 | 60 | 0.1 (0.2) | 4.3 (4.4) | 0.9 (1.0) | 3.5 (3.7) | 3465 |
| ledger | 48 | 31 | 0.1 (0.2) | 4.3 (4.4) | 3.3 (3.4) | 3.7 (3.9) | 7151 |
| prefix_sums | 46 | 39 | 0.1 (0.2) | 4.9 (5.1) | 12.7 (12.8) | 4.3 (4.7) | 12424 |
| ring_buffer | 81 | 68 | 0.3 (0.3) | 15.6 (15.9) | 176.6 (179.0) | 5.8 (5.9) | 11742 |
| sort | 52 | 53 | 0.1 (0.1) | 5.7 (5.8) | 7.7 (7.8) | 4.2 (4.7) | 8115 |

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

The slowest search is `ring_buffer`. Most of it comes from its `main`, which now creates its own buffer: before that
change the program had 55 obligations and took 53 ms. On that older program, the search is about a tenth slower than
before it learned products and permutations (48 ms).

## Branches in a row

The code after an `if` is walked once per branch, so the obligations double with every `if`:

| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |
|---|---|---|---|---|---|---|---|
| 2 `if`s in a row | 7 | 6 | 0.1 (0.1) | 2.9 (3.1) | 0.1 (0.1) | 2.9 (3.1) | 285 |
| 4 `if`s in a row | 9 | 30 | 0.1 (0.1) | 4.1 (4.2) | 0.5 (0.5) | 3.2 (3.3) | 1270 |
| 6 `if`s in a row | 11 | 126 | 0.1 (0.1) | 13.3 (13.6) | 3.1 (3.2) | 3.9 (4.1) | 4630 |
| 8 `if`s in a row | 13 | 510 | 0.1 (0.1) | 78.0 (78.8) | 17.9 (18.1) | 6.6 (6.8) | 17061 |
| 10 `if`s in a row | 15 | 2046 | 0.2 (0.2) | 493.6 (500.3) | 98.6 (99.1) | 17.1 (17.2) | 65379 |

Ten are bearable and twenty wouldn't be. Join points are on the [roadmap](ROADMAP.md).

## What isn't measured

- Compiled code: there is no native backend.
- Memory use, and larger programs. The examples have between 41 and 120 lines.
- Other verifiers. Nothing here says that Troth is faster or slower than any of them.
