# Reusing proofs between runs

Status: **built on 2027-01-01**, in another way than this page proposes ([decision 22](../decisions/0022-certificates-are-kept-and-checked-again.md), [what decided it](../../research/LOG.md#28-which-certificates-still-fit-after-an-edit), [how to use it](../GUIDE.md#proofs-from-the-last-run)). The rest is the proposal of 2026-12-28, which only its author has reviewed. Keys such as
`leino2015caching` refer to [REFERENCES.bib](../../research/REFERENCES.bib). [What was read](#what-was-read) says how much of
each source was opened. **Inference** marks a conclusion of mine that no source and no proof backs.

**Since 2026-12-31, there is a program that changes the picture.** For [the JSON parser](JSON.md), with 2,684 obligations, `troth prove` takes 25 s and 160 s of processor time. In a debug build, where it takes 30 s, and with 170 obligations less, making the obligations takes 1.3 of them, checking the certificates 1.3, and samples and warnings 2.5. The rest, about 80 %, is the search.
Ten obligations take half of it, one alone 12.6 s. That passes after every change to one function, and `troth build` and `troth serve` search again too. What follows was written before that, about small programs.

## Recommendation

**Don't build a cache yet.** The search takes 3 to 15 % of the time of `troth prove` in 7 of the 8 examples. In the eighth,
`ring_buffer`, it takes 74 %, and nearly all of that is one obligation. A cache can save this part and no more, because
`trothck check` always runs. There are cheaper gains. Four changed lines in how Rust reads the obligations cut `orders` from
157 to 79 ms in a scratch copy, where a perfect cache would save 11. Do this first, then look at the one slow proof in
`ring_buffer`. If larger programs change the picture, **keep certificates, never verdicts**, one for each obligation. This
needs no new theorem.

## What was measured

Release build, Apple M3 Pro, commit `bace4b0`, medians of 11 runs in ms, other jobs on the machine. The parts were timed
inside of one process, and the search runs on several threads. Its time is `verify::prove` without the two calls of `trothck`.

| Program | Obligations | Obligations made and read | **Search** | Check | Samples | Total | Search, share | Slowest obligation, alone |
|---|---|---|---|---|---|---|---|---|
| `array_ops` | 72 | 5.8 | **3.4** | 4.8 | 15.7 | 33.2 | 10 % | 1.9 |
| `binary_search` | 30 | 5.2 | **1.7** | 3.8 | 6.4 | 20.3 | 8 % | 0.8 |
| `bounded` | 39 | 4.6 | **0.8** | 3.8 | 11.9 | 24.3 | 3 % | 0.3 |
| `ledger` | 31 | 4.5 | **1.7** | 3.8 | 7.9 | 21.2 | 8 % | 0.8 |
| `orders` | 63 | 92.5 | **10.9** | 12.0 | 28.6 | 147.8 | 7 % | 5.2 |
| `prefix_sums` | 39 | 5.2 | **2.9** | 4.1 | 8.4 | 23.9 | 12 % | 1.9 |
| `ring_buffer` | 56 | 15.5 | **112.0** | 5.2 | 15.8 | 152.3 | 74 % | 109.3 |
| `sort` | 45 | 5.3 | **3.9** | 4.1 | 9.3 | 26.1 | 15 % | 2.9 |

Missing from the columns: compiling (up to 0.3 ms), the test for contracts that can't be met (about 3 ms), and the rest of
the program.

**The checker is cheap**: 4 to 12 ms, and about 3 ms of each call is starting the process.

**Failing programs** aren't slow because of the search either. Seven broken variants of the examples took 16 to 155 ms, with
0 to 13 ms of search, except for one of `ring_buffer` with 111 ms, again from the slow obligation. In one, looking for a
counterexample took 77 of 94 ms.

**Reading is the surprise.** For `orders`, `trothck vcgen` runs 8 ms and prints 719 kB. Then `Ob::read` in
`crates/core/src/sexpr.rs` takes 76 ms. `Term::read` and `Form::read` call `s.atom()` to see whether they have an atom, and
for a list this formats the whole list into an error message, at every level. Two `ok_or(format!(..))` do the same. A match on
`Sexpr::Atom` and `ok_or_else` bring the 76 ms to 1.2. (This is done since, on branch `joins-fixes`.) For `troth prove` as a process, before and after in the scratch copy:

| | `array_ops` | `binary_search` | `bounded` | `ledger` | `orders` | `prefix_sums` | `ring_buffer` | `sort` |
|---|---|---|---|---|---|---|---|---|
| Now | 38.2 | 24.4 | 28.3 | 25.3 | **156.9** | 28.5 | 159.5 | 30.2 |
| Patched | 36.7 | 22.6 | 27.4 | 24.6 | **79.2** | 26.8 | 150.5 | 29.0 |

**What this doesn't show.** The examples are small, up to 73 obligations. The search can grow much faster than the rest: a
function with 6 independent `if`s on array elements took 126 ms for its postcondition, and with 8 the search gave up after
592 ms. A cache helps with the first and not with the second, since there is no certificate to keep.

## What an edit leaves intact

I put a statement at the top of each function in turn, once `let _zz: u64 = 7;` (one more variable) and once `assert 7 < 8;` (one
more hypothesis), and compared the obligations with those from before. The rows are the edits in the function with the most
search time.

| Edit | Obligations | Same text | Same after numbering variables by first use | An old certificate fits after moving it |
|---|---|---|---|---|
| A comment, any program | all | all | all | all |
| `let` in `sort` | 45 | 12 | 45 | 45 |
| `assert` in `sort` | 46 | 6 | 6 | 45 |
| `let` in `orders`, `next` | 63 | 24 | 63 | 63 |
| `assert` in `orders`, `next` | 64 | 23 | 23 | 63 |
| `let` in `ring_buffer`, `main` | 56 | 34 | 56 | 56 |
| `assert` in `ring_buffer`, `main` | 57 | 32 | 32 | 56 |

"Moving" means that the variables from some number on go up by one, and that hypotheses are found by their text. A Rust copy
of the checker then decided whether it fits.

- Obligations of other functions don't change, because a call only uses the contract. So a store for each obligation
  contains what a store for each function would give, and more.
- A hash of the plain text misses just where it matters: 129 of 132 ms of search, on one thread, remain after an edit in
  `main` of `ring_buffer`.
- A new hypothesis defeats every hash of the whole obligation. Old certificates as *suggestions* still work: in all edits of
  all functions, every obligation was covered except the new `assert` itself.
- The column on numbering compares texts only. I never moved a certificate through such a numbering.
- These two edits are easy, because they add nothing that a proof needs. I didn't measure changed invariants or contracts.

## If it is needed later

**What a certificate depends on.** `Ob.check` runs it on the hypotheses, in their order, and the negated goal. Label, kind
and names don't matter. The version of the checker matters only for whether the certificate is still accepted.

**Key.** SHA-256 (`sha256.rs` exists) of the hypotheses and the goal, with variables numbered by first use, and a version of the
certificate format. **Entry.** The certificate with the same numbering. **Lookup.**

1. The key is there: rename the variables back, and try the certificate with the Rust copy of the checker. Certificates also
   use fresh variables that the obligation doesn't have. These need a numbering too.
2. It isn't, or the certificate fails: try the certificates of the same function from last time, moved as above.
3. Otherwise search, as today.
4. Always: `trothck check` on the whole program, and its exit code decides. If it rejects a certificate from the cache, which
   means that the Rust copy has a bug, drop it, search again and check again.

| Danger | What happens |
|---|---|
| **Poisoning** | Somebody writes a wrong certificate. `trothck` rejects it, and we search. The worst is lost time, or a huge certificate, which the limits on size and memory have to stop. A wrong program can't pass |
| **Stale entries** | Everything that a certificate depends on is in the key or is checked again |
| **Remembered failures** | Don't store them. They depend on the prover's version and its step limit, and a wrong one hides a proof |
| **Races** | Write to a temporary file, then rename. Two runs that write the same key write equally good certificates |
| **Size** | The examples need 4 to 47 kB of text per program. Delete the oldest above a fixed size |
| **A shared cache** | The same argument holds for certificates from strangers. But it tells others which obligations we have, so keep it local |

`troth prove --evidence` writes certificates already. The smallest version reads the last evidence file as suggestions,
without a new format.

## What has to be proved

Nothing. `source_sound` holds for **every** list of certificates, so it doesn't matter where they come from:

```lean
theorem source_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) … -- `cs` is arbitrary
```

Skipping the checker for functions that didn't change would be different. It needs a check for each function, and a lemma
that they add up:

```lean
def checkFn (P : Troth.Prog) (i : Nat) (cs : List Cert) : Bool      -- core, the obligations of function `i` only
theorem check_iff (hl : S.lower = some P) :
    (∃ cs, S.check cs = true) ↔ P.ok = true ∧ ∀ i < P.length, ∃ cs, checkFn P i cs = true
```

The lemma looks provable (inference; I didn't try). But then somebody has to remember "function `i` passed", and that is a
stored verdict, which our rule forbids. With 4 to 12 ms for the whole check there is no reason to want it. If a check ever
takes seconds, run `checkFn` for all functions in parallel in one process, and store nothing.

## Compared with others

| System | What it keeps | What it trusts | For us |
|---|---|---|---|
| **Dafny** (`leino2015caching`) | Results for each procedure, found by checksums of the procedure and what it depends on; the fine-grained version keeps them for each statement. On recorded sessions it was 17 % faster than the coarse one on average | The checksums and the stored result | The same edits, but verdicts. One session gained nothing, because one slow check took most of the time: our `ring_buffer` |
| **Why3** (`bobot2014sessions`) | A session file with proof attempts for each goal. Checksums find goals that changed, whose attempts become obsolete. "Shapes" pair old goals with new ones by similarity | That the prover said yes. A replay runs the provers again (`web_why3doc`) | Step 2 above is this idea. We can be careless with the pairing, because the certificate is checked |
| **F\*** (`web_fstarhints`) | Unsat cores: which facts Z3 needed | Z3, which proves the goal again from these facts, and may fail | Close to ours in spirit: a hint and not a verdict |
| **Lean, Lake** (`web_lakeref`) | Build products, with a hash of all inputs | The hash and the stored file | Good for `trothck` itself, not for proofs |
| **Rattle** | See [RATTLE_ANALYSIS.md](../../research/RATTLE_ANALYSIS.md) | The record of its proof assistant counts 31 accepted false statements, 21 of them through the cache | Why verdicts are out |

## Effort

Lines, not days, because I have no basis for days.

| Step | Guess | Why |
|---|---|---|
| Fix the reader | 4 lines | Done in a scratch copy. All 8 examples verify; the test suite wasn't run on it |
| Read the last evidence as suggestions | 150–250 lines in Rust | Moving certificates took 50 dense lines in the experiment. Reading, matching and tests are missing there |
| A store on disk with hashes | 150 lines more, and its tests | Lookup, renaming, deletion, limits |
| Parallel `checkFn` | 200–400 lines in Lean | A weak guess |

## Risks

- **Of waiting:** nobody notices when programs get slow. `report.rs` could print the time of the search next to the total.
- **Of a cache:** `trothck` still guards against wrong proofs, but bugs show up less often. A prover that got worse looks
  fine as long as the old certificates fit. Tests and CI have to run without the cache.
- **Of the numbers:** load from other jobs, one machine, small programs. The ratios are large enough that this doesn't change the
  recommendation (inference).

## What would change this recommendation

- The search takes more than half of the time in typical programs, and more than about one second in total. The planned matching
  engine is the first program that could get there.
- An editor integration checks after each keystroke. Then even 100 ms matter.
- `troth mutate` becomes slow. It proves nearly the same program many times, which is ideal for reuse. Today all 8 examples
  take 0.07 to 0.65 s each.

## Open questions

1. Is a time limit for the search as a whole better than the step limit for each obligation?
2. Should the samples run at the same time as the search? They take 19 to 49 % of the time in the seven examples other than
   `ring_buffer`.
3. Does the evidence file stay a record for others, or may it also be an input? I propose one format and two files.

## What was read

| Source | Read | Used for |
|---|---|---|
| `leino2015caching` | Most of §2 to §4 | Dafny |
| `bobot2014sessions` | All but the references | Why3 |
| `web_why3doc` | The parts on obsolete goals and `replay` | Why3 |
| `web_fstarhints` | Most of the wiki page, which is from 2017 | F\* |
| `web_lakeref` | The parts on traces and caches | Lake |

No tool of these was run. The programs for the measurements aren't in this branch.
