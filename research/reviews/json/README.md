# Review of the JSON parser

By fresh agents, not by a human, and not independent of the project. The program is described in [JSON.md](../../../docs/design/JSON.md).

## 1. The contract, before there was a program

2026-12-31. An agent that hadn't written any of it got the design, the grammar and the small model of nested brackets, and was asked which wrong parsers would meet the contract, and where the grammar differs from the RFC.

**The grammar says what RFC 8259 and RFC 3629 say.** [`rfc.py`](rfc.py) reads the rules as they stand in the RFCs, and tries all ways to apply them. [`spec.py`](spec.py) is `grammar.troth` in Python. For 829,001 texts,
33,323 of them JSON, both said the same. [`translation.py`](translation.py) compares `spec.py` with `grammar.troth` itself, in Troth's interpreter, on 3,000 right and damaged `Json`s: no difference. The neighbours that replace the rules for
arrays and objects are the same as the rules for all sequences of up to 16 tokens. 26 of 26 weakened specifications were noticed.

After that, the grammar changed: whether a string is a name is a field instead of a kind, and a token is a clause for each kind. The author changed the scripts to match, and ran them again: 428,825 texts, 27,131 of them JSON, no difference, and 3,000 `Json`s, no difference. Of 27 weakened specifications,
one went unnoticed at first: without `!t.name`, `{"":"":""}` is JSON. The specification was right, but no text was long enough to show it. With a group of texts for that, all 27 are noticed.

**What it found wrong was around the grammar.** All of it was in the design, before the program was written.

| | Finding | What came of it |
|---|---|---|
| 1 | Nothing tied `step` to `parse`. [A program that refuses everything](claims/always_refuses.troth) was verified | The claims are about `step` |
| 2 | `start` promised nothing. [A program that begins with a `[` that nobody sent](claims/wrong_start.troth) was verified | `start` ensures an empty text |
| 3 | Nothing was said about texts over the limit. [A program that leaves out the piece that is too much, and goes on](claims/forgets.troth), was verified | A flag that stays set, and an answer of its own |
| 4 | [A proof that never returns](claims/never_returns.troth) is verified, as `partial` | All functions are `total`, and the test looks at it |
| 5 | What is written was described by where each token is found, so that bytes in between were free | Each token has its exact place |
| 6 | "The only file that somebody has to read" was false | The design names what has to be read |
| 7 | The reason why neighbours are enough was wrong, though the claim is right | Corrected |
| 8 | Sentences that promise too much: `null` begins with `n` too, there are other exit codes, the byte that is named isn't always the first impossible one | Corrected |
| 9 | Byte order marks and surrogates had a wrong reason, and the limit was missing in the table | Corrected |
| 10 | A comparison with Python has to decode UTF-8 strictly first, and leave numbers as text | Done so |
| 11 | A text has many `Json`s, because `sizes` says nothing outside of strings | Harmless. The design says so |
| 12 | No sample satisfies the `requires` of the theorem, so the tool warns that it may say nothing | A test shows that it holds for real texts |

To repeat it, with `troth` built, `python3 compare.py` takes two minutes, `python3 compare.py mutants` two more, and
`python3 translation.py ../../../target/debug/troth ../../../examples/json/grammar.troth` a few seconds. The programs in `claims/` say at their top how to run them.
