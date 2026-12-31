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

## 2. What the author did with the finished program

2026-12-31, on macOS on ARM. This isn't a review, because it is by the agent that wrote the program.

**[JSONTestSuite](https://github.com/nst/JSONTestSuite)**, at the commit in [PINS.md](../../PINS.md), with [`others.py`](others.py) and the native program:

| Texts that | Accepted | Refused |
|---|---|---|
| have to be accepted, 95 | 95 | 0 |
| have to be refused, 188 | 0 | 188 |
| may be either, 35 | 21 | 14 |

So nothing is different from what it asks for. Of the 14, 13 aren't UTF-8 as RFC 3629 defines it: Latin-1, three in UTF-16, cut off, too long, a surrogate or above U+10FFFF. The other one begins with a byte order mark. The 21 are numbers that are too large or too exact for a machine, halves of surrogate pairs written with `\u`,
and 500 nested arrays. Of the 22 texts in its other folder, 19 are accepted, and 3 aren't UTF-8.

**Python's `json`**, with strict UTF-8 and without `NaN` and the two infinities that it adds: 100,000 random texts with up to two damages, 40,986 of them accepted by both, and the texts of JSONTestSuite. No difference in what is accepted, and Python reads the same from the output as from the input, numbers as text and all members in order.
Two texts are too deep for Python. Written again, every output stays as it is.

**71 mistakes**, one at a time, with [`planted.py`](planted.py). 51 are in the program and 20 in the specification. Three of them, about seven digits and about definitions that are always true, come from the review below.

| Noticed by | Program | Specification |
|---|---|---|
| The proof | 47 | 16 |
| [The tests](../../../crates/troth/tests/json.rs) only | 4 | 0 |
| [`one_text.troth`](../../models/json/one_text.troth) only | 0 | 4 |

The four that only the tests notice are about which byte is named in `not JSON: byte 3`, which is only tested. The last four are promises about the output that say less, such as nothing about the line feed at the end. They were noticed by nothing at first, because the program keeps a weaker promise too. Now there is a proof that the
specification allows one output only for one and the same `Json`, one that the first two bytes tell the three answers apart, and a test that these are refused if the specification says less.

## 3. The finished program

2026-12-31, by another fresh agent, of commit edfb883. It got the program, the documents and the tests, and was asked to break the claim. **It found no text that is judged or written wrongly,** with a second recogniser of its own, written from the RFC's rules, on 42,394 and 34,130 texts, and on 857 in random pieces, up to 400 kB.
It read the grammar against both RFCs and found them the same. What it found wrong is what the documents say about the proof.

| | Finding | What came of it |
|---|---|---|
| 1 | **Serious.** The claims promised something about their own result, and only their bodies tied that to `step`. The design named the contracts alone. [Two wrong programs](two_steps.py) keep every line that it named, and were verified as `total`: one refuses every text, the other only those of 4,321 bytes, and passed all tests. A program with a `main` beside `step` was verified too, and `troth build` would start that | Both claims go through the whole input, from `start` on. The design says that their bodies have to be read. Both programs are refused, and the test looks for a `main` |
| 2 | Nobody noticed when the claims or the messages said less. `is_refusal` and `is_too_long` could be `true`, both claims could be about short texts only, and the number in `not JSON: byte 1234567` could lose its first digit | `one_text.troth` proves that the first two bytes tell the answers apart. A test holds the text of the claims, and since section 4 that of the specification too. Another one has a case with seven digits |
| 3 | "The specification allows one output only" is proved for one and the same `Json`, and a refusal may name any byte | Corrected in three places |
| 4 | Sentences that promise too much: that the tokens are the same in all `Json`s (the number of `END`s isn't), that `requires` is false for every wrong text (one `Json` for each is tried), how much memory it needs (31 bytes for a byte of a large text, and up to 170 if all are brackets), how fast a function alone is proved, and which byte is named for a broken token in the wrong place | Corrected, and three cases for the last one |
| 5 | Counts in ROADMAP.md that somebody else counts differently | Corrected, or given as a range |
| 6 | `others.py` couldn't tell `1` from `"1"`, `spec.py` left out a condition that `opens` has, and `planted.py` missed 6 of 174 texts | Corrected, and all three ran again |

It didn't check the 100,000 texts against Python, 60 of the 68 planted mistakes, any time in BENCHMARKS.md, `troth serve`, or texts near 10^12 bytes.

## 4. The claims as they are now

2026-12-31, by a third fresh agent, of commit 55bed6f. It was asked for a wrong program that is verified and leaves alone what somebody has to read. **It found none that gives a wrong answer.** Refused were the two programs of section 3, a `step` that counts calls and lies at the third one, an `is_state` that is always true or rules that out,
a `start` or `step` with a `requires` that can't be met, an `accepts` that promises `false`, and output before the end. It also gave each of the 140 words in the two texts a second meaning. Either that is an error, or nothing changes.

| | Finding | What came of it |
|---|---|---|
| 1 | **Serious for the tests.** Nothing noticed a change in `grammar.troth` that the program goes along with. White space could include the form feed, and the messages could say less after their first two bytes | The test holds the text of `grammar.troth` too, and there is a case with a form feed |
| 2 | A verified program can give no answer: one that needs 2^62 bytes for texts of 4,321 bytes ends with code 3. That is so for every program in Troth, and the design didn't say it next to the claims | The design says it there |
| 3 | The top of `grammar.troth` still named the contracts alone as what is proved, which is finding 1 of section 3 again | Corrected |
| 4 | `serve_exact` is about a list of inputs, not about the loop that reads them. Six sentences promised a little too much, such as "exactly" without the limit of 10^12 bytes | Corrected |

It didn't run `troth serve`, and took the grammar, the planted mistakes, the times and the comparisons with others as they are. In the program, one comment was changed after this section.

## 5. What the agent that ordered the work checked

2026-12-31, on the finished branch, by an agent that had written none of it, but that wrote the task. It read `grammar.troth` against RFC 8259 and RFC 3629, `parse.troth`, `minify.troth` and `exact.troth`, and all changes since section 4, to the search and to the test `dialogue`. **It found nothing wrong.** It didn't read `tokens.troth`.

- It proved the program again and gave the exported files to `trothck` alone: accepted. With another byte for white space in the `ensures` of `only_json` or of `every_json`, or in the `requires` of `every_json`, the same certificates are rejected.
- Both programs of `two_steps.py` are refused.
- The native program against `JSON.parse` of Node, with strict UTF-8: 23,737 texts, made from JSONTestSuite, from pairs of tokens and at random, 7,440 of them accepted. No difference in what is accepted, what Node reads from the output, or in the bytes that are left out. That script isn't kept.
