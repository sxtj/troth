# Research and engineering log

One entry per question. Newest last. Numbers are from one Apple M3 Pro with 18 GB, macOS, debug build of `troth`, unless an
entry says otherwise. "Commit" is where the change or the measurement can be repeated.

## 1. Can a run still take the computer down?

- **Question.** After the crash on 2026-12-28, can a heavy run outlive its supervisor or pass its limit?
- **Hypothesis.** The first `limit.py` was enough.
- **Method.** Kill `limit.py` and `troth` with SIGTERM, SIGINT, SIGHUP and SIGKILL while a child allocates memory or
  sleeps. Compare the resident size with the footprint of a process whose pages the system compresses.
- **Result.** The hypothesis was wrong, twice. A killed `limit.py` left its job running, and so did a killed `troth` with
  `trothck`. The resident size leaves out compressed pages. Both are fixed ([decision 10](../docs/decisions/0010-resources-are-limited.md)).
- **Limits.** Memory is sampled, so a process can pass its limit for a moment.
- **Repeat.** `python3 tools/limit_test.py`; `cargo test -p troth --test checker`. Commit `3f8a674`.

## 2. Why does `cargo test` take 45 seconds?

- **Hypothesis.** The unoptimised prover is the bottleneck, so optimise that crate in the `dev` profile.
- **Result.** Negative: 33 seconds, because the time is in a few long single-threaded tests. Dropped. Splitting two of them
  by seed and running all test programs side by side takes 22 seconds, with the same cases.
- **Repeat.** `python3 tools/limit.py --seconds 600 6 python3 tools/test.py`. Commit `3f8a674`.

## 3. Why did an array literal of 200 elements take 12 seconds and 500 MB?

- **Hypothesis.** The search is slow on long chains of stores.
- **Method.** Size of the obligation text and time of each phase for literals of 25 to 200 elements.
- **Result.** The hypothesis was wrong. The generator was the cause: the bounds check of each store named the array after
  all earlier stores, so the text grew with the cube of the number of elements. A store doesn't change a length, so the
  check now names the array before them. Proved, and core's meaning is unchanged.

  | Elements | Before | After |
  |---|---|---|
  | 50 | 0.12 s | 0.04 s |
  | 100 | 1.17 s, 3.1 MB of obligations | 0.09 s, 0.29 MB |
  | 200 | 12 s, 500 MB of memory | 0.30 s, 50 MB of memory |

- **What it doesn't solve.** A contract about all elements still needs a case per store with a term as long as the chain:
  100 elements went from 3.4 to 2.4 seconds only. Naming the array after each store might help. Not tried.
- **Repeat.** `cargo test -p troth --test proofs obligations_of_stores`. Commit `22f6a16`.

## 4. Can the theorems say what `prove` and `invariant` mean in the source?

- **Hypothesis.** Yes, without a change to core, because the safety argument already carries every contract.
- **Result.** Confirmed: `source_claims`, [decision 11](../docs/decisions/0011-audited-runs.md). The missing piece was
  that the entry values of parameters survive in core.
- **Check against an empty theorem.** `Statements.lean` has five programs whose audited runs find a false contract, and
  `audit_test.sh` plants two lowerings that drop contracts. Both used to pass every proof.
- **Attack by a reviewer** who proposed a statement of their own before seeing this one
  ([report](reviews/FOUNDATIONS_AUDIT.md), section 5): of ten wrong lowerings, the first version refuted those that lose
  `prove`, invariants, `old` or `requires`. It didn't imply `ensures` of inner calls; the second version judges it. Still
  invisible: loop measures, and code that no run reaches.
- **Repeat.** `formal/audit.sh`, `formal/audit_test.sh`. Branch `claims`.
