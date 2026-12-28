# Benchmarks

Measured on 2026-12-28 on an Apple M3 Pro (11 cores, 18 GB) with macOS 26.6.2, Rust 1.90.0 (release build) and Lean
4.37.1. Repeat with

```sh
cargo run --release -p troth --example bench -- examples/*.troth
```

Each number is the median of 20 rounds in milliseconds, with the maximum in parentheses. Other programs were open, with a
load average of about 3.

- **Compile**: parse, check types, lower, and print the core program.
- **vcgen** and **Check**: one run of `trothck` each. Starting the process and exchanging files is part of it, about
  3 ms.
- **Search**: finds the certificates, on one thread. `troth prove` uses all cores.

## Examples

| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |
|---|---|---|---|---|---|---|---|
| array_ops | 120 | 77 | 0.2 (1.5) | 5.6 (16.4) | 8.7 (16.8) | 4.9 (7.1) | 17291 |
| binary_search | 41 | 35 | 0.1 (0.1) | 5.3 (5.4) | 2.9 (2.9) | 3.6 (3.8) | 4868 |
| bounded | 61 | 60 | 0.2 (0.2) | 4.3 (4.5) | 1.0 (1.0) | 3.5 (3.7) | 3465 |
| ledger | 48 | 31 | 0.1 (0.2) | 4.2 (4.3) | 3.3 (3.4) | 3.7 (3.9) | 7138 |
| prefix_sums | 46 | 39 | 0.1 (0.2) | 4.9 (5.1) | 12.9 (13.0) | 4.3 (4.6) | 12254 |
| ring_buffer | 81 | 68 | 0.3 (0.3) | 15.7 (15.9) | 178.2 (180.3) | 5.5 (5.7) | 11742 |
| sort | 52 | 53 | 0.1 (0.1) | 5.5 (5.8) | 7.7 (7.8) | 4.0 (4.2) | 8113 |

`troth prove examples/sort.troth` takes 28 ms in all (one run), including 300 sample runs for each function.

The slowest search is `ring_buffer`. Most of it comes from its `main`, which now creates its own buffer: before that
change the program had 55 obligations and took 53 ms. On that older program, the search is about a tenth slower than
before it learned products and permutations (48 ms).

## Branches in a row

The code after an `if` is walked once per branch, so the obligations double with every `if`:

| Program | Lines | Obligations | Compile | vcgen | Search | Check | Certificates, bytes |
|---|---|---|---|---|---|---|---|
| 2 `if`s in a row | 7 | 6 | 0.1 (0.1) | 2.8 (3.0) | 0.1 (0.1) | 2.8 (3.0) | 285 |
| 4 `if`s in a row | 9 | 30 | 0.1 (0.1) | 3.9 (4.0) | 0.5 (0.5) | 3.0 (3.2) | 1270 |
| 6 `if`s in a row | 11 | 126 | 0.1 (0.1) | 13.3 (13.6) | 3.1 (3.2) | 3.7 (4.4) | 4630 |
| 8 `if`s in a row | 13 | 510 | 0.1 (0.1) | 79.7 (81.5) | 18.2 (18.3) | 6.4 (6.5) | 17061 |
| 10 `if`s in a row | 15 | 2046 | 0.1 (0.1) | 505.0 (511.6) | 99.9 (100.4) | 16.6 (17.9) | 65379 |

Ten are bearable and twenty wouldn't be. Join points are on the [roadmap](ROADMAP.md).

## What isn't measured

- Compiled code: there is no native backend.
- Memory use, and larger programs. The examples have between 41 and 120 lines.
- Other verifiers. Nothing here says that Troth is faster or slower than any of them.
