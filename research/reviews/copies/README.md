# Review of the notes about copies

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. Reviewed: branch `copy-notes` at `e86c279`, against `7e7937d`, on 2026-12-31. The author has shortened this report and added what stands after "Since then".

**Result: no program computed a wrong result or a wrong fault. One can need twice the memory at once. Some notes gave a false reason, and some documents promised more than is true.**

## Findings

1. **A program can need up to twice the memory at once,** and end with exit code 3 where the version before didn't ([peak.troth](cases/peak.troth)). `if .. { b = a; .. return ..; }` doesn't need `b` any more, so `a` is only borrowed, and the caller keeps it. Since then: in [the design](../../../docs/design/MOVES.md) and PROGRESS.md. Nothing changed.
2. **No test noticed two mistakes in `sink.rs` that would change results:** a loop whose body always returns, but which doesn't run ([loopgap.troth](cases/loopgap.troth)), and an `assert` in a branch that reads the second variable ([assertgap.troth](cases/assertgap.troth)). The code was right. Since then: both are tests.
3. **The reason in a note could be false,** in 81 of 7,975. After a loop, "changed or returned later" was said of an array that the next round reads ([loopreads.troth](cases/loopreads.troth)), and "read again later" of one that a loop only changes ([keptloop.troth](cases/keptloop.troth)). Since then: fixed as I proposed, with tests, and an array that a loop only returns doesn't count as read. A few are still false, see the end.
4. **Notes, and refusals by `--no-copies`, where no element is ever copied.** Matching the same enum twice was one ([matchtwice.troth](cases/matchtwice.troth)). Since then: `x = y` also waits for a branch or a loop that changes neither, as I proposed, so this one and [branchread.troth](cases/branchread.troth) are gone. Two owners that only read are still noted, and the documents say so.
5. **A program can have more places that copy than before,** if both branches need the array ([arms.troth](cases/arms.troth)): 11 of 2,313 random programs, and 883 have fewer. Each run makes as many copies as before or fewer. Since then: PROGRESS.md says so.
6. **Three sentences in the documents** were too general. Since then: corrected.

## What did not break

| What | Amount | Result |
|---|---|---|
| `sinkcheck`: core before and after `sink.rs`, by an evaluator written from Semantics.lean | all 4,735,908 bodies of up to 4 statements from a small set, and 2,000,000 random larger ones | the same results. No statement lost, made twice or moved to another block |
| `sinkplant.py`: does that see mistakes? | those of the author and mine | every one that changes a value |
| `compare`: native programs against Lean | 2,013 source programs of `moves.py`, `../native/arrays.py` and `gen.rs`, and 300 in core: 17,694 runs that return, 5,666 faults | no difference |
| `compare`: against the version before | the same runs | no more shared or copied arrays, or bytes in all. 45 count more at once |
| `serve.py`: programs with `start` and `step` | 60 with 5 pieces of input | the same as `troth serve` |
| `cli.py`: `troth build` with and without `--no-copies` | 18 files | the same as before, apart from the notes |
| `reasons.py`: the reasons, by another analysis of core | 7,975 | see finding 3. With the fix, 1,907 of 1,907 are right |
| Copies in the Rust text against recorded ones | all programs above | the same number, in order |

I planted 14 mistakes. Four got through, two of them in finding 2 and two that only make a reason false. Since then: the code that five of them were in is gone. `planted.py` has the other nine and four new ones, and the tests notice all of them.

## The final version, by the author

Another agent, who had written none of it, has read the final `sink.rs` line by line and found no mistake. It ran nothing for that.

- `sinkcheck`, with all bodies of up to 4 statements and 1,000,000 other random ones: no difference. It first called 19,437 of them wrong, and with the reviewer's own proposal it does too: an assignment that is inside of a branch or a loop can read `y` where it read `x`, and `sinkcheck` wanted the text of before. Now it compares only
  the place, the label and the variable that is assigned, and leaves the rest to the values. It still sees every planted mistake that changes a value (`sinkplant.py`). A seed also gives the same bodies each time now.
- `compare`, with 611 other random programs, against Lean and the version before: no difference.
- `../native/planted.py`: of the 58 mistakes about moved and shared arrays, the notes and `sink.rs`, two got through at first. Both keep an array in memory for too long, and the tests for them had no second owner any more. They have one again.
- `reasons.py`: 5 of 2,588 are false, and with the reviewer's proposal 7. They say "read again later" in a loop, where the array only goes to a variable that nobody reads. The compiler counts that as reading, and makes the copy.

## Not checked

Linux, another version of `rustc` than 1.90, and arrays of other lengths than two in `sinkcheck`. Finding 4 is about what I found, and there may be other copies that nobody needs.
