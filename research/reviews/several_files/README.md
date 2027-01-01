# Review of programs in several files

By an AI agent (Claude) that had written none of it, on 2026-12-31, at `54362f6`. That doesn't replace a review by a person. It got the code, the documents and these claims, and tried to break them:
an answer is about all files that it lists, no file changes what another one means, every message names the right place, one file works as before, and no source file is overwritten or ignored.

**Result: one command said "verified" for a wrong contract.** It is fixed, with a test that failed before.

## Findings

1. **`troth prove --evidence` read each file twice.** `echo 'fn wrong(x: u64) -> u64 ensures { result > x } { x }' | troth prove /dev/stdin ok.troth --evidence ev` ended with "2 files: verified" and exit code 0. A pipe is empty the second time, so the proof was about `ok.troth` alone, and the manifest had the SHA-256 of an empty text.
   Without `--evidence` the answer was right. With one file, the version before stopped with "the program has no functions", so this was only possible since there can be several. Since then: each file is read once. `a_file_is_read_once` in `tests/files.rs`.
2. **`troth build a.troth NAME` printed a NAME that ends in `.troth` as it is**, also with control characters in it, so it could look like another message. The version before refused such a name. Since then: refused again.
3. **What changed for command lines that worked or failed before** wasn't all in [decision 21](../../../docs/decisions/0021-several-files-are-one-program.md): `troth build broken.troth b.troth` complains about `b.troth` now and not about the error in the first file, and in `troth run a.troth id 5//b.troth`, the last argument is still the number 5. Since then: it says so.
4. **Answers that look the same.** One file with the name `a.troth + b.troth` gives the same line from `troth check` as two files, and one with the name `2 files` ends with `2 files: verified`. JSON is clear. Names can look the same with letters of another alphabet. Since then: nothing but a sentence in the decision.
   A link to `/dev/stdin` as a second name for it is listed as a file and read as empty.
5. **Sentences that promised too much:** the order of files changes on which values `troth prove` tries a function, and with that a counterexample. "Ends in `.troth`" was nowhere explained for `.troth` alone, for capitals, and after a first name with `--`. A file with a `main` changes what `troth build` makes of a program with `start` and `step`. Since then: corrected.
6. **`troth build a.troth .troth` overwrites a file with that name**, as it always has. Since then: in the decision.
7. In a cycle of types, a type in another file changes which one gets the blame. The test says now that its neighbours define no types.

## What was tried

| What | Amount | Result |
|---|---|---|
| `commands.py`: every command, for several files and for the same text in one, with faults, mutants, notes, evidence, hashes and approved contracts | 77 programs, 2,029 pairs of runs, 9,552 places | the same |
| `cut.py`: the items of a program in files in a random order, with empty files, CRLF, and no line break at the end. The places are computed without code of `troth` | 820 cuts, 1,809 files, 14,986 places | the same answers and the right places |
| `neighbours.py`: a damaged file among good ones | 6,000 files | the same errors, except for 3 of finding 7 |
| `files_random.rs`: text that is cut anywhere | 25,650 cuts | an error exactly if one part has one alone |
| `files_random.rs`: a name of one file defined in another one | 89,703 | 45,551 refused, the others change nothing |
| `old_new.py`: one file, also damaged, with the version before and this one | 720 programs, 9,693 pairs of runs | the same, byte for byte |
| `build` with a source as its output, by a link, by capitals, and by another form of the same letters | a few of each | no source was lost, except as in finding 6 |
| 1,500 files at once, strange names, a folder, bytes that aren't UTF-8 | a few of each | as expected |

`plant.py` plants 17 mistakes in the version of the review. One of them doesn't fit the code since. `tests/files.rs` noticed 11, and other tests one more. The line of a note about a copy, a first file that `troth build` overwrites, the same name twice, and a failed proof that doesn't list the files got past all of them.
These four are in the tests now. The last one, another choice among names that are taken twice, is no mistake.

**Not checked:** a file that somebody changes while `troth` reads it, Linux, and `troth serve` when `requires` turns out false. 400 larger random programs took too long for `cut.py`, and the 60 smallest were used.

The author of the change fixed what is above. Since then, an agent that had written none of it has read the whole change to `crates/troth/src` as it is now, and repeated the first finding on it. It found nothing wrong. Nobody else has read the new tests. `findings.sh TROTH TROTHCK` shows findings 1, 2, 3 and 4.
