# Review of the certificates that are kept between runs

By an AI agent (Claude) that had written none of it, on 2027-01-01, at `3126711`. That doesn't replace a review by a person. It got the code, the documents and six claims, and tried to break them:
no cache makes `troth` accept a wrong program, or refuse a right one; without `TROTH_CACHE` nothing changes; the file is never damaged, and no other file is lost; every certificate of an unchanged program is found again, and nearly all after an edit; and the tests notice mistakes in all of this.

**Result: no wrong program was accepted. But a file made on purpose could stop `troth` on a right program, in every run, and two of the claims were false as they were written.** About one certificate in 1,200 was never found again, and a file could be overwritten that wasn't a cache.

## Findings

1. **One line of 245 KB fills the memory.** An `inst` can put a large term into a formula at thousands of places, and nothing limits that. `troth` stops at its limit with exit code 2, before it can drop the line, so it happens again in the next run. 64 MB of empty or very short lines take 2.3 to 3.4 GB.
   Since then: **not prevented.** The message says to try without `TROTH_CACHE`, and the documents say that a file made on purpose can do this. The author of the change decided that, because nothing is accepted because of it, and whoever can write a file of yours can usually do worse. That doesn't hold for a cache that is shared or downloaded.
2. **One line of 15 KB took 127 seconds.** For each bracket, `Term::read` and `Form::read` wrote the text of an error that there wasn't. Since then: only if there is one. The same file takes 6.8 seconds, as without it. Nothing limits the time in general: 2,000 lines with large terms (61 MB) ran for more than 35 seconds, and `TROTH_SECONDS` only stops `trothck`. A certificate that holds but is slow in Lean costs its time in every run (28 seconds for 810 KB).
3. **6 of 20,988 certificates of real programs, and 77 of 80,709 of random ones, were never found again**, although nothing had changed. Half of the 6 names a variable that none of the facts has. For the others, a fact that looks the same was taken for the one that is needed (`programs/decoys.troth`, `unrelated.troth`).
   Since then: each fact comes with its old place, which is tried first, and a variable that isn't known keeps its number. So an unchanged program gets the same certificates back. Nothing is lost any more, of 20,277 and 81,242 (the same 600 random programs).
4. **`CACHE.PID` was overwritten**, also through a link that somebody had put there. Since then: a random name, and never a file that exists.
5. **Other things that were lost.** Since then, all of these are fixed, except for the last one:
   - An earlier folder of evidence, if `TROTH_CACHE` names somebody's notes.
   - The certificates of all other programs, if `trothck` was killed once. Now only those that were used in that run are.
   - Certificates of programs that end at about the same time, and notes that somebody writes to that place meanwhile. Now the file is read again before it is written.
   - The rights of the file, and that it was a link. A read-only file was replaced too. Now it stays.
   - A pipe never ended, and `/dev/null` counted as an empty cache. Now both are errors.
   - Two processes that write in the same moment still keep the certificates of only one of them.
6. **Many obligations with the same goal are slow.** For 4,000 functions with one each, finding the proofs took 0.61 seconds instead of 0.33, and the worst case grows with about the fourth power of the facts (190 facts: 5.6 seconds of processor time). Since then: as it was. The parser takes half as long with the cache, and the JSON parser a fifth.
7. **Nothing said that `trothck` had refused a certificate that the Rust copy of the checker had taken**, which would be a bug. Since then: a note. A certificate that `trothck` can't read counts as refused too.
8. **`cargo test` uses `TROTH_CACHE` if it is set.** `tools/test.py` doesn't. Since then: in the handoff.

**14 of 28 planted mistakes got past the tests.** The ones that matter: forgetting to drop refused certificates, storing what `trothck` didn't accept, trying a certificate without the Rust check, taking a file that can't be read for an empty one, losing what other programs had, and writing the file in place.

## What was tried

| What | Amount | Result |
|---|---|---|
| `fuzz.rs`: changed caches for programs that don't verify | 1,639 runs | none accepted |
| `fuzz.rs`: the same for right programs, all small | 881 runs | all accepted |
| `oldnew.py`: without a cache, with the version before and this one: `prove` (45 of 123 files), `serve`, `build`, `mutate`, `check`, `tree`, `core`, `run` | 2,043 comparisons, about 150 of them of folders of evidence | the same |
| `again.rs`: prove, and then again without a search | the examples, the lexer, the parser, the matching engine, the JSON parser, 600 random programs | finding 3 |
| `interrupted.py`: stopped around the moment of writing | 40 runs, 4 of them surely in the middle | the cache was usable each time |
| `files.sh`: notes, links, rights, folders, eight programs at once | one of each | findings 4 and 5 |
| `hostile.py`, `full.py`, `wide.py`: caches and programs that should be slow | a few sizes of each | findings 1, 2 and 6 |

**The fixes,** at `e93e7c8`, were checked by the same agent, which hadn't written them either. Nine checkers that misbehave led to exactly one second try each, and never to a wrong program. Of 1,272 more runs with changed caches, none gave a wrong verdict, and no certificate of an unchanged program was lost (20,991 of real programs, 65,972 of 500 other random ones).
It found that a link to a file that isn't there yet was still replaced, and so was a read-only cache, and five sentences that promised too much. All of that is corrected, and only the author has read these last corrections. A `troth` that is killed while it writes leaves a file with a random name behind. That is in the guide.

**Not checked by the review:** Linux, `root`, containers that share a file, a full disk, loss of power, random damage with large programs, and the limit of 4 GB itself (finding 1 was seen with 1 and 2 GB).

The scripts are for the version of the review. `plants.py` is for the one with the fixes, and has 38 mistakes, 11 of them in what was fixed. The tests notice 37. The last one, reading more than 64 MB of a file, costs memory and nothing else.
