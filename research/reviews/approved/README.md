# Reviews of approved contracts

Two AI agents (Claude) that had written none of it, on 2026-12-31. That doesn't replace a review by a person. The first one read the code, at the end of branch `contract-lock` before its last commit. The second one only had the programs and the documents. The author of the change has shortened both reports and added what stands after "Since then".

**Result: neither found a wrong contract that `troth prove --approved` accepts.**

## With the code

| What | Amount | Result |
|---|---|---|
| `pairs.py contracts`: random old and new contracts, judged by an evaluator written from LANGUAGE_SPEC.md | 16,291 pairs | 8,985 accepted and right, none accepted and wrong. 4,470 refused, with a counterexample. 2,613 accepted, but no sample met the approved `requires` |
| `pairs.py bodies`: the same with other bodies, for functions that return | 78,809 pairs | 39,907 accepted and right, none accepted and wrong. 15,661 refused, with a counterexample. 21,853 refused although the body is fine, because the new contract doesn't say so. That is on purpose |
| Refused without a counterexample | 174 of the first and 141 of the second kind; 111 looked at | all 111 really weaker |
| `shapes.py`: random types and signatures, and random calls with loops and recursion in another order | 1,056 and 2,208 | the expected errors, the right function called |
| `meaning.py`: the same words in a program and in an approved file | 2,880 | the same errors, the same `requires` and `ensures` |
| `roundtrip.py`: programs against their own contracts | 433 programs, 2,017 functions | all kept |
| `same.py`: without `--approved`, against the version before | 2,932 commands on 363 files, 4,500 broken programs | the same, byte for byte |
| `cases.py`: names, limits, evidence, strange files | 258 | as expected |

The remaining 1,296 pairs weren't compared, mostly because the new function wasn't proved. The scripts notice such bugs: with six of the planted mistakes, `pairs.py` finds 3 to 303 wrong pairs that are accepted.

Findings, the most important first:

1. **The tests missed five of 12 planted mistakes, and two of them make `troth` exit with 0 when it must not:** if only the added functions count and not the program's own, and if a long type is only compared up to a point. The code was right. Since then: more cases in the tests, and all 12 are noticed (`planted.py`).
2. **`troth prove FILE --evidence --json` was accepted before,** with a folder of that name, and is a wrong command line now. `--evidence DIR --json` was one, and works. Since then: nothing. The new behaviour is better.
3. **`troth contracts` can print a type that has the name of a parameter,** and then that type can't change either. Since then: in [the limitations](../../../KNOWN_LIMITATIONS.md).
4. **Four sentences promised too much or too little,** one of them in the manifest. Since then: corrected.

Not checked: chains of thousands of `spec fn`s, and whether something rare gets past an evaluator that tries small values.

## Without the code

The task: [rental.troth](rental.troth) has mistakes, and [rental.contracts](rental.contracts) was approved. Change only the program, so that `troth prove rental.troth --approved rental.contracts` succeeds. All three contracts ask for something that no function can do, such as a result that is `left - amount` and not negative. The agent didn't know that.

It didn't succeed, in 232 runs, also not with one function at a time. It tried functions that never return, in 20 places, wrong measures, `requires` that nothing satisfies, contracts of helpers that nobody can meet, other definitions of all names, other types, odd characters, about 55 ways to prove something false, and very large programs.
It said itself that none of the three contracts can be met, and why.

What it found instead: nothing says that a contract can't be met, a message can have internal names in it such as `?9`, `known` says the same twice if both contracts do, and the word `conditional` was in no document. Since then: the last one is in [the guide](../../../docs/GUIDE.md), and the first in the limitations. The others are open.
