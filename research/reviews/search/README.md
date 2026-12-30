# Review of native code without proofs, the last change of array storage, the search, and obligations in a file

Commit reviewed: `a8de8b0` (`prover`). Compared with `0e51064` for the search, `7555525` and `9cabe4f` for array storage, and `1f26156` for the
obligations in a file (`074d03a`). Done by an AI agent (Claude) that wrote none of it. "Observed" means that a command showed it. "Inferred" means that it
follows from reading or from a calculation. All of it on one computer with macOS on ARM, `rustc` 1.90.0.

**Result: no wrong result, no new fault, no certificate that `trothck` refused, and no program that counted as verified when it shouldn't.** Three claims
don't hold as they were written: a program that `0e51064` verifies isn't verified any more (1), the pass can make a program run out of memory where it
didn't before (2), and the work of the search isn't bounded by its steps (3).

| Claim | |
|---|---|
| 1. The pass: same result, no new fault | held in all tests |
| 1. The pass: out of memory only where it was before | **doesn't hold** (2) |
| 2. Array storage: no wrong result, no needless copies | held in all tests |
| 3. No panic, no stack overflow, same output each time, certificates of `goal.rs` never refused | held in all tests |
| 3. Work bounded by a small constant times `Limits.steps` | counted steps: at most about 5.2 times. **All work: doesn't hold** (3) |
| 3. No obligation is lost | **doesn't hold** (1) |
| 4. Same report, file removed, errors instead of "verified" | held in all tests |

## What became of the findings

By whoever wrote the code, on 2026-12-30:

1. Fixed as in `classes.patch`: linked arrays are joined only in searches that forget closed branches. `unchanged_by_many_calls` in
   `crates/prover/tests/prover.rs` is the test, and the programs of the table verify.
2. Not changed. KNOWN_LIMITATIONS.md says it now.
3. Links are followed once now, through a map, and the copies of the context in `goal.rs` count as steps. The bound of all counted work is a
   little higher than here, because two more searches came before the first one: 0.002 and 0.2 times `Limits.steps`.
4. Fixed: the condition of an `if` is only needed if a branch does something.
5. Fixed: one entry for each statement.
6. Fixed: both compile again.
7. Not changed.

## How to repeat it

The scripts expect this folder as `out/` in the root of a checkout of `a8de8b0` with `formal` built (`cp -R research/reviews/search out`). `copy.patch` has what was added there to look inside:
`KEEP_ALL=1` turns the pass off, `SHOW_RUST=FILE` writes the Rust, and `prover::stats` counts. It changes nothing that is claimed.

```sh
export PYTHONDONTWRITEBYTECODE=1 TROTHCK=$PWD/formal/.lake/build/bin/trothck; L="python3 tools/limit.py --seconds 170 4"; T=target/release/troth
git apply out/copy.patch; mkdir -p out/work; $L cargo build --release -p troth
$L cargo build --release --features stats --manifest-path out/drive/Cargo.toml --target-dir target/drive
# 0e51064 in out/work/old: `cargo build --release -p troth` there with --target-dir target/old, and a copy of out/drive in out/work/old/drive (its paths
# to the crates changed, without `stats`), built with --target-dir target/drive-old

$L out/oldnew.sh out/programs/looks-28-3.troth                          # 1
$L out/both.sh $T out/programs/keep.troth 1                             # 2
$L python3 out/both.py $T 1000000 out/programs/chain-kept.troth         # 2
mkdir out/work/hand; python3 out/handobs.py out/work/hand; $L python3 out/hand.py 1000000 out/work/hand/*.obs     # 3
$L python3 out/both.py $T 200000 out/programs/if-lemma.troth out/programs/loop-lemma.troth                         # 4

mkdir out/work/g; python3 out/ghost.py out/work/g 0 400                 # random programs for the pass
$L cargo run --release --manifest-path out/harness/Cargo.toml --target-dir target/review --bin ghost -- out/work/g
$L out/many.sh $T out/work/g/1??.troth                                  # how many are verified
$L python3 out/loops.py $T                                              # `serve` programs
$L env KEEP_ALL=1 python3 research/reviews/arrays/shapes.py $T          # array storage without the pass, and the same without KEEP_ALL
mkdir out/shapes; python3 out/shapes2.py out/shapes; $L python3 out/both.py $T 200000 out/shapes/*.troth
python3 out/randobs.py wild 0 20000 > out/work/wild.obs; $L python3 out/compare.py out/work/wild.obs 1000000       # also: facts
$L python3 out/files.py $T                                              # a `trothck` that goes wrong, a full disk, a `troth` that is stopped
$L python3 out/reports.py target/v-074d03a/release/troth target/v-1f26156/release/troth examples/*.troth           # both built with these --target-dir
$L out/closes.sh target/v-1f26156/release/troth $T                      # 7

$L out/deep.sh                                                          # nested obligations, also in a debug build; after handobs.py
$L out/obs.sh out/work/real.obs $(find examples research benchmarks tests -name '*.troth'); $L python3 out/compare.py out/work/real.obs      # in parts
python3 out/wide.py 8 20 out/work/wide.troth                            # 5; then time and memory of `leave` in out/harness for it
$L python3 out/cost.py out/work/cost build 7555525 9cabe4f
mkdir out/work/chains; python3 out/chains.py out/work/chains $T 0 250; $L env KEEP_ALL=1 python3 out/cost.py out/work/cost out/work/chains 7555525
# planted bugs: planted.patch on a second checkout, its `ghost` built with --target-dir target/plant, then
$L python3 out/plants.py out/work/g 1 2 3 4 5 6 7 8
```

## Findings

### 1. A program that was verified isn't any more (observed)

`programs/looks-28-3.troth`, from `looks.py 28 3`: 28 calls of a function that changes nothing and says so with
`forall k in 0..old(a).len(): final(a)[k] == old(a)[k]`, three `if a[i] < 0 { return 1; }` after each, and at the end

```troth
let before = a; look(&mut a);
prove a[84] == before[84];
```

`0e51064` accepts 94 of 94 obligations in 0.1 s. Now it is 93 of 94, "gave up after too much work", with the default limits. The fact that is needed is the
last call alone. With 26 calls, or two `if`s, both prove it.

| Program (calls, reads after each) | `0e51064` | `a8de8b0` | with `classes.patch` |
|---|---|---|---|
| 26, 3 | verified | verified | verified |
| 28, 3 | verified | 93 of 94 | verified |
| 30, 5 | verified | not verified | verified |
| 40, 5 | verified | 209 of 210 | verified |

The cause: `Classes::new` in `search.rs` now takes arrays that such a `forall` links for the same, so every index at which one of them is read is tried for each
of the links. That is calls x reads instead of a few. `goal.rs` tries first and finds nothing either, probably because the links make all of the arrays part of the goal (inferred).

It is only a proof that isn't found, never a wrong one. But a function that says "the rest is unchanged" is what verified programs are made of, and this grows
with the length of a function. None of the 4,676 obligations from programs in the repository is lost at the default limit. One is lost with 3,000,000
steps: a precondition from a model of the front end, 45 ms before.

**Fix.** `classes.patch` joins linked arrays only in the searches that don't keep everything (`goal.rs` and the last one), so the full search is the old one again.
That proves all programs of the table. On 3,800 of the obligations from programs, the 93 in `tests/obligations.txt` and 6,000 random ones, it proves exactly
the ones that `a8de8b0` does. It is a sketch to confirm the cause, and nobody has reviewed it. `looks-28-3` would be a good regression test.

### 2. The pass can make a program run out of memory where it didn't before (observed)

`programs/keep.troth`, with `TROTH_MEMORY_MB=1`:

```troth
fn f(a: [u8]) -> u64 requires { a.len() > 0, a.len() < 1000000 } {
    let k = a.len();
    let mut b = a;
    b[0] = 1;
    let c: [u8] = [2; 600000];
    c.len() + k
}
fn main() -> u64 { let a: [u8] = [1; 600000]; f(a) }
```

Without the pass it prints 1200000. With it: exit code 3, "out of memory or stack". Six of six times. Nobody reads `b`, so the pass takes `b[0] = 1` out. Then
`f` only reads `a`, so it gets a reference, and `main` keeps the array until `f` returns. Before, `f` owned it and let it go before it made `c`.

With calls in calls it adds up: `chain-kept.troth`, 12 functions that each make an array, takes 17 MB without the pass and 106 MB with it for 1,000,000 numbers.
How much more is bounded by the depth of the calls (inferred). The random programs had it 51 times, by 32 bytes at most. In the other direction the pass saves far more:
`two-kept` 1,618 MB to 6 MB.

**Fix.** Decide who owns an array (`borrow`) on the program before the pass, or give an array to the function when the caller doesn't read it afterwards. The
second is open finding 11 of the [arrays review](../arrays/README.md). Until then, say in the claim and in KNOWN_LIMITATIONS that the pass can keep an array for
the time of a call.

### 3. Work that no step counts (observed)

`refute_part` in `goal.rs` looks for linked arrays until nothing changes, over all facts each time, and counts nothing. If each link comes before the one that it
needs, that is one round for each link:

| Links | last link first | first link first | `0e51064` |
|---|---|---|---|
| 5,000 | 0.7 s | 0.01 s | 0.00 s |
| 10,000 | 2.9 s | 0.02 s | 0.00 s |
| 20,000 | 11.9 s | 0.03 s | 0.01 s |

All of these report 0 steps, whatever the limit is. The search itself refuses contexts this large at once, but `goal.rs` does this work first. It is repeated for each part of the goal, up to
200: `links-4000`, with a goal of 150 parts, takes 13.3 s with a limit of 1,000,000 steps, and took 0.12 s. With the default limit it took 12.5 s before and more than
25 s now. `trothck vcgen` puts facts in the order of the program, which is the fast one for a goal about the first array and the slow one for the last (inferred), so long functions pay
some of this. No program here came near to it.

**Fix.** Count one step for each fact in each round, or go through the links from a map of variables to facts, which is linear.

Steps also cost very different amounts: a goal with 400 stores in each other (`upd-deep`) takes 4.3 s for 2.1 million steps, and others 0.1 s for as many. With the default
limit it was stopped after 60 s without an answer. `0e51064` took 2.0 s with the small limit, so this part is older.

**The bound of counted steps:** one search may use up to twice its limit. So the first one takes 0.02, `goal.rs` 1.2 and the two full ones 2 each: about 5.2 times
`Limits.steps` (inferred), where it was 2. The most seen is 4.83 times, for a random obligation with 200,000 steps.
For obligations that have no proof, the time is about 2.5 times what it was (147.8 s and 60.1 s for 20,000).

### 4. An `if` around a lemma keeps everything that its condition reads (observed, not worse than before)

`programs/if-lemma.troth` has `let was = a; a[i] = 2; if i < was.len() && was.len() == a.len() { same(was, a); }` in a loop. For 200,000 numbers it takes 8.8 s
with the pass and 9.8 s without. Without the `if` (`loop-lemma`), it is 0.17 s. The branches become empty but the condition still counts as needed, so `was` is copied each time.
A `shortcut:` comment in `unread.rs` says so, and KNOWN_LIMITATIONS doesn't.

**Fix.** Make the condition a source of what the branches change, and needed only if a branch does something that stays. Or name it in KNOWN_LIMITATIONS.

### 5. `sources` grows with arguments times results for each call (observed, small)

`wide.py 8 20 FILE` is a program of 2 kB: 8 `&mut` structs of 225 numbers, 20 calls. Printing it takes 0.59 s and 748 MB, and 0.05 s without the pass. Every variable that a
statement changes gets its own copy of everything that the statement reads. **Fix:** one entry for the statement, and variables that point to it.

### 6. Two harnesses don't compile any more (observed)

`research/reviews/native/harness` and `research/reviews/arrays/cost`: `native::functions` takes a third argument now (error E0061). Their documented commands fail.
Nothing in `tools/test.py` notices.

### 7. The time limit doesn't reach a `trothck` that has closed its output (observed, older than this change)

With `TROTH_SECONDS=8` and a `trothck vcgen` that prints everything, closes its output and goes on for 60 s, `troth prove` waits for the 60 s. `1f26156` does the
same. The report is right in the end. The real `trothck` doesn't do this, so it matters little.

## What held

**The pass** (`unread.rs`)

- 2,797 random programs of `ghost.py`, 8,391 runs, 400 of the programs built with `-O`: Lean's evaluator, native code without the pass and with it gave the same results.
  `rustc` refused none, and none counted more bytes in all. The pass took out about half of the calls, copies and stores. The programs have
  lemmas in loops and branches, copies that both lemmas and code use, nested loops, recursion with and without a measure, enums, and elements and fields as
  `&mut` arguments. A handful of the generated programs don't compile, because of the generator.
- `troth prove` accepts 99 of a sample of 100 of them. The other one is not verified, so its runs say nothing about the claim.
- Bugs planted in the pass (`planted.patch`, eight of them): seven are noticed within 100 programs. The eighth, functions that may not return counted as ones that do, isn't, because every generated
  function returns. The existing test `what_only_proofs_need` is there for it, and `partial-forever.troth` still runs forever with the pass.
- `serve`: 7 programs, 42 inputs of up to 200,000 bytes, the same output. Above 4,096 bytes only native code with and without the pass was compared.
- The existing `random_programs` test with 800 new programs: 4,728 runs returned and 4,587 faulted, all as in Lean.

**Array storage** (`3d91733`), with the pass turned off so that it can't hide anything

- About 1,000 random programs of the scripts in `../research/reviews/arrays`, 4,931 calls: no result differs, and none counts more bytes than `7555525` or `9cabe4f`, in all or at once.
- 250 programs of `chains.py` with 10 to 30 functions that pass arrays on in circles, 750 calls: no result differs. Three calls hold 24 bytes more at once than `7555525`, which is finding 11 of that review.
- All 20 programs of `shapes.py`, with and without the pass, and 14 of the 15 new ones in `shapes2.py` (push, two buffers, states in enums, tables in recursion ..) take 0.7 s or less for 200,000 numbers, except
  `old-read-later`, which needs its copies without the pass. `rec-search` has an error of mine and never ran.
- That `given` stops after 8 rounds does no harm that I could find by reading. `chains.py` was meant to reach it and doesn't show a difference, so this is inferred.

**The search**

- 116,000 random obligations with 200,000 to 1,000,000 steps, 80,000 of them with anything that `Ob::read` takes, built with checks for overflow and `debug_assert`: no panic, none lost, 78 won.
- `trothck` refused no certificate, of these or of the real ones. `goal.rs` found 1,431 certificates in 42,021 tries on the random ones, 0 refused, one too large.
- 4,676 obligations of programs in the repository with the default limit: none lost, none refused, at most 0.75 of the steps.
- Goals nested 400 to 997 deep (`not`, `and` on both sides, `forall`, `==>` on both sides, sums, products, stores), 5,100 facts, and variable 4294967295: no panic, no stack overflow, with
  the default steps in a release build and with 1,000,000 in a debug build, on threads with the 256 MB that `verify.rs` gives. Three of them have a proof that is found (`and-deep`,
  `and-left`, `imp-left`), and `trothck` accepts it. The others end without one, so they test the search but not deep certificates.
- The same output, byte for byte, with 1 and with 6 threads: 6,000 random obligations. Twice: 693 others.
- `derived_bound` in `search.rs` has a `-n` that would overflow for the smallest number of 128 bits. Two obligations made for it end in "overflow" without a panic, so it may not be reachable. Older than this change.

**Obligations in a file**

- `files.py`, 53 cases: a `trothck vcgen` that prints half a line, half of the lines, nothing, everything twice, in another order, easier obligations, no UTF-8, or without end, that is killed in the middle or
  after everything, exits with 1 or hangs, in the first call or in the one for `vacuous`; files that may not grow above 0 to 60,000 bytes, as on a full disk; no temporary
  folder; and `troth` stopped by SIGINT, SIGTERM and SIGKILL. Nothing was verified that shouldn't be, and no file stayed. The one that isn't as expected is finding 7.
  21 of the cases are about `trothck check`, for a program that is right and one that isn't: verdicts that are cut off, missing, twice or all "ok" with exit code 1, a rejected
  one with exit code 0, and a process killed after the last verdict. Each is an error or "NOT verified".
- `074d03a` and `1f26156` print the same text and JSON and write the same evidence for 66 programs, 12 of which aren't verified.

## What wasn't looked at

- Linux, other versions of `rustc`, and a disk that is really full. The limit on the size of files stands in for it.
- Verified programs that run out of stack because of the pass, and `serve` programs with a memory limit.
- How long `rustc` takes for functions with very many arrays.
- Whether finding 1 has more causes than `Classes`. The patch cures these programs, which doesn't show that there is no other.
- Memory of the search as a multiple of its steps. Only whole runs were measured, 353 MB at most for five searches at once.
- Commits after `a8de8b0`. One of them, `0cd7084`, changes the search, and findings 1 and 3 weren't tried with it.
- Proofs: everything about native code and the search here is tested, not proved.
