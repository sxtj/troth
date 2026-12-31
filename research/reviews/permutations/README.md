# Review of permutations by positions

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. Reviewed: branch `permutation-positions` before its commits were put together, against `7e7937d`, on 2026-12-31. The author has shortened this report and added what stands after "Since then".

**Result: I found no certificate that makes `trothck check` accept a false obligation, no false contract that verifies, and nothing that was proved before and isn't now. But for elements with several fields, the search missed a proof that the guide promised.**

## Findings, the most severe first

1. **The last step of a shift wasn't found for elements with two or more fields**, only for `[i64]`. The documents said that `prove a == g;` isn't needed any more. The search counted each pair of tables that isn't right as a wrong guess. With several columns, whose writes can be left out one by one, there are many, and after four it
   gave up and also forgot the right one. Since then: it counts facts and not pairs, and forgets nothing. With up to 12 fields the step is found, in 4.5 s, and with 20 it isn't.
2. **Enums with two variants and no fields:** `permutation(b, a)` from positions wasn't found if one is the element or its first field. Since then: found if any field is an integer or a `bool`. If the enum is all of the element, it isn't ([limitations](../../../KNOWN_LIMITATIONS.md)).
3. **Four facts with wrong positions for the same two arrays hide the right one.** I also expected it of facts that say of a few elements that they are equal, after a change during the review. Since then: a test with five of them passes, because they all suggest the same. The limit stays.
4. **A last element that is written after the loop** needs a `prove` with positions for all elements. Since then: in the guide.
5. **Two steps by positions** need `prove permutation(b, a);` in between, and `b[k] == a[p[k] - 1]` isn't found. Open.
6. **The search can take longer.** For 12 writes to each of two equal arrays and a wrong claim, it was 0.04 s, and is 19 s. Memory stays small. Since then: in the limitations.
7. **Documents:** CORE.md said that lemma arguments can be any terms, but not all can. `merge_sort` had no time in BENCHMARKS.md. That no counting sort can be proved was too strong. Since then: corrected.

## What did not break

| What | Amount | Result |
|---|---|---|
| `statement.py`: the lemma in `trothck` and its copy in Rust against CORE.md, with one change to each statement | 4,000 tables, 8,024 probes each | no difference |
| `brute.py`: whether the statement is true, for all small assignments and for random ones | 453,685 and 240,000 | always. Without any one condition, there is a counterexample |
| `random_obs.py`: random obligations, all certificates and changed ones | 2,800, with 2,568 changed | 1,180 of the changed ones accepted, none of them for something false |
| `stolen.py`: certificates of the right merge sort for wrong ones | 6 | refused |
| `programs.py`: random programs that move elements, judged by running them | 8,049 programs, 1,512 verified, 183,052 runs | no wrong result |
| Wrong claims by hand | 9 | none verified |
| The same obligations with the search before | 2,800, and 18,691 in the programs of the repository | none lost, 44 more, twice the time for the random ones |
| Large certificates: 60,000 columns, 100,000 writes in `p` | | 0.4 s, no crash |
| `formal/audit.sh` | | passes |

I planted 15 mistakes of my own, of which 11 were judged. The proofs or tests notice four. Seven get through, six of them in the search, which nobody has to trust: they can lose proofs or time. The other one is in a test, which then never changes a `permindex` in a certificate. Since then: of the other four, three are in the reader of `trothck`. Tests notice that it forgets a column. With the other two it reads more texts as the same lemma, which nothing notices. `planted.py` has the mistakes of the author.

## Not checked

The search after the fixes: the author ran `random_obs.py` on it (600 obligations, 11 more proved than before, none lost, nothing false accepted), and nobody else has read it. Native code. A computer other than a Mac.
