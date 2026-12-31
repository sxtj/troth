# A JSON parser

Status: built, 2026-12-31, on macOS on ARM. No human has read it yet, and nobody independent has reviewed it.

A program that reads JSON and writes the same JSON without white space, or says that it is none. It is the second larger program that isn't a compiler, after the
[matching engine](MATCHING_ENGINE.md), and the first one in several files. It is there for two reasons: to learn what the language lacks
([what it said](../../ROADMAP.md#what-the-json-parser-said)), and to have a proof about something that others have defined,
[RFC 8259](https://www.rfc-editor.org/rfc/rfc8259), and that others have tests for.

## What it does

```
$ cd examples/json
$ troth build grammar.troth tokens.troth parse.troth minify.troth exact.troth minify
$ echo '{ "a": [1, 2.50, "é"] }' | ./minify
{"a":[1,2.50,"é"]}
$ echo '[1,]' | ./minify
not JSON: byte 3
```

It reads all of its input, and answers when the input ends. The answer is one line. The bytes of every token stay as they are, so `2.50` stays `2.50`. Bytes are counted from 0.

The number says where reading stopped: at the token or the character of a string that can't stand there, or at the first byte that can't go on with a number or a word, or at the
end of the text. That isn't always the first byte that no JSON text could have there: in `"\u00g0"` it is that of the `\`, where the character starts.

A native program made of `start` and `step` ends with exit code 0 also for `not JSON`, so a script has to look at the answer. It takes the first two bytes, because `null` begins with `n` too.
Codes 2 and 3 mean that input or output failed, or that the memory was too small, and then the answer isn't whole.

## Files

| File in `examples/json/` | What is in it | Lines of code | of them run |
|---|---|---|---|
| `grammar.troth` | What a JSON text is, and what is written. Only definitions | 105 | 0 |
| `tokens.troth` | From bytes to tokens | 303 | 146 |
| `parse.troth` | Which bracket is around each token, and whether it may stand there | 122 | 47 |
| `minify.troth` | The text without white space, and `start` and `step` | 148 | 88 |
| `exact.troth` | The proof that the program accepts JSON and nothing else | 194 | 0 |

Lines of code are those with more than a comment. Of the last file, 86 lines look as if they would run, but nothing calls them: a function there is a theorem, and a loop is an induction.

They don't compile alone. Programs that go through all `.troth` files in a folder don't look into folders below it, so nothing takes one of them for a program.
[A test of its own](../../crates/troth/tests/json.rs) takes them together.

## What is proved

`is_json(text, j)` in `grammar.troth` says that `j` is a way to read `text` by the rules of the RFC. The two claims are the contracts of the last two functions in `exact.troth`. Both are about `step` itself,
and about any state in which all of the input so far is `text`:

1. **`only_json`**: at the end of the input, `step` writes a JSON text without white space, or a line `not JSON: byte `, digits. In the first case `text` is JSON, and what is written is its tokens,
   all of them, byte for byte, in the same order, with nothing between them, and a line feed. For the same tokens, [only one text](../../research/models/json/one_text.troth) is that.
2. **`every_json`**: if there is a `j` with `is_json(text, j)`, it is the first case.

So the program writes JSON exactly if the text is JSON. The contracts of `start` and `step` in `minify.troth` say what stands before that:

3. `start` returns the state in which the input so far is empty.
4. `step` puts every byte of its input behind the ones before it, and writes nothing until its input is empty.
5. If the text gets longer than 10^12 bytes, the answer is `too long`, no matter what follows. Numbers 1 and 2 are about texts that aren't.

There is no fault, and every function returns. The last matters for number 2 in particular: a function that never returns has every contract, so `partial` next to the name of a theorem would mean that nothing is proved.
All functions are `total`, which the test looks at.

**To know what is proved, somebody has to read** `grammar.troth`, the contracts of `only_json` and `every_json` with `has_read`, and those of `start` and `step` with `is_state`, `goes_on` and `is_answer`. The other
clauses are steps on the way, and can't make a claim wrong.

**Only tested:** which byte is named. That what is written is JSON again, and the same when it is read a second time. That the native program does the same as its source, as for every program, and that the front end reads the files as they are meant.

**Not in a contract, but in the loop around it:** that `text` at the end is all of the input follows from numbers 3 and 4, call by call. Nobody has put them together in a proof. `serve_exact` in Lean is about the calls.

## The specification

The RFC has 30 rules, and 24 without the six for brackets, commas and colons. Each rule with something to say has a definition here, with the rule above it, and rules that only name a character are written into the others.
A rule with a `*`, a `/` or a `[ ]` leaves open how it is applied, and a contract has no recursion to try all ways. So **a `Json` says how**:

- **`tokens`**: where each token starts and ends, and what kind it has. In a number also where `int` and `frac` end, and for a string whether it is a name.
- **`open`**: for each token, the number of the bracket around it. This is the tree: what stands directly in an array or object has its bracket as `open`, also the commas and the bracket at the end.
- **`sizes`**: for each byte at which a character of a string starts, how many bytes it has.

Then each rule is a claim about one token, or about two that are next to each other, and nothing refers to itself. This replaces recursion: after `]`, the open bracket is the one that was open before the `[`, `t[t[i].open].open`.

A text has many `Json`s, because `sizes` says nothing outside of strings, and nothing is said about tokens after the last. Where the tokens are, their kinds and their brackets are the same in all of them.

**The rules for objects and arrays** are written as what may come right after what, directly in one bracket. `[ value *( , value ) ]` allows these neighbours: `[` and a value, `[` and `]`, a value and `,`, a value and `]`, `,` and a value.
A list that starts with `[`, ends with `]` and has only such neighbours is one that the rule allows, and the other way round. The reason is that what may follow a symbol is the same wherever it stands in the rule. For
`{ string : value *( , string : value ) }` that is only so if the string before the colon isn't taken for a value, which is why a token has a `name`. The last token of a value is never `[`, `{`, `,`, `:` or a name, so what comes after a value can be told
from what comes after these. **This step from the rule to the neighbours isn't proved in Troth.** It is what a reader has to follow, and [a script](../../research/reviews/json/README.md) has compared both for all sequences of up to 16 tokens, and for one pair of brackets of any length.

**Is it shorter than the parser?** The definition of JSON has 89 lines and what is written 16, next to about 280 lines that run. So it is a third, and most of its lines are one rule each.
The proof is larger than both together: about 490 of all 872 lines.

## What the RFC leaves open

| Question | Here | Why |
|---|---|---|
| Bytes that aren't UTF-8 | Refused, also overlong forms and what is above U+10FFFF | Section 8.1 demands UTF-8 between systems |
| The surrogates U+D800 to U+DFFF as bytes | Refused | RFC 3629, section 3, forbids them. The rule `unescaped` alone doesn't |
| `"\ud800"` without its other half | Accepted, and stays as it is | The grammar allows it. Section 8.2 only warns |
| The same name twice in an object | Accepted, and both stay | Section 4: names SHOULD be unique |
| Numbers that are too large or too exact for a machine | Accepted, and stay text | Section 6 allows limits, and we don't need one |
| Depth | No limit but memory | Nothing here is recursive |
| Size | 10^12 bytes, and then an answer of its own | Section 9 allows a limit. The program counts bytes in `u64`, and has to know that sums fit |
| A byte order mark | Refused | Section 8.1: nobody may add one to text that is sent over a network, and a parser may ignore it. The grammar has none |
| Other forms, such as comments or a comma at the end | Refused | Section 9 allows a parser to accept them, and then `not JSON` would say less |

An empty text and two values after each other aren't left open. The grammar has exactly one value.

## How it works, and why in this way

1. `all_tokens` cuts the text into tokens, up to the first that is bad or the end. It doesn't know about nesting.
2. `nest` goes through the tokens once more. It sets the bracket around each and whether it is a name, and stops at the first that can't stand where it does.
3. `places` and `compact` say where each token goes, and copy it.

**The first two are two passes because of the proof.** As one pass, the loop had 212 obligations, and the search gave up on 19 of them after 353 seconds of processor time, because 250 facts were known at each. The program would be simpler and need less memory with one. For the same reason, there is one clause for each kind of token, and five
kinds of bad ones instead of one.

**To prove that every JSON text is accepted**, `exact.troth` follows somebody else's `Json` and our own token by token. White space ends at the same byte in both, because no token starts with white space. A token that starts at the same byte has the same kind, because the first byte decides
that, and ends at the same byte: a number, because ours goes as far as it can and what follows theirs is white space or a symbol, and a string, because no byte starts characters of two sizes. Then the same rule decides whether it can stand there. So if ours stopped before the end, theirs has a token there that is
none, or that can't stand there.

## What was tried first

Whether "exactly if" can be proved at all was the risk. So it was tried with [the smallest grammar that has it](../../research/models/json/brackets.troth), `value = 1 / [ value *( , value ) ]`, before anything else. Both directions were verified,
with 118 obligations. It needed an `open` for every place, also for the one after the last byte: with a special case for the first byte, three proofs weren't found.

**Before the program was written, a fresh agent attacked the contract**, [with this result](../../research/reviews/json/README.md). The grammar held. The claims around it didn't: a program that refuses everything would have been verified, because nothing tied `step` to `parse`. So would one that begins with a `[` nobody sent,
one that forgets a piece when the text gets too long, and a proof that never returns. That is why the claims are about `step`, why `start` has a contract, and why there is a third answer.

## Tests

- [Own cases](../../crates/troth/tests/json.rs) for each rule, right and wrong, natively, and two of them in the Lean semantics in pieces of one byte. 100,000 brackets natively, because the interpreters stop at 10,000 elements in an array.
- That `every_json` isn't about nothing: its `requires` is true for every right case, and false for every wrong one.
- [JSONTestSuite](https://github.com/nst/JSONTestSuite): all 95 texts that have to be accepted are, all 188 that have to be refused are, and of 35 that may be either, 21 are accepted. Python's `json` accepts the same of 100,000 random texts, and reads the same from the output. Neither runs in CI.
- 68 planted mistakes: 63 are refused by the proof, 3 noticed by the own cases, and 2 by [a proof](../../research/models/json/one_text.troth) that the specification allows one output only.

[The report](../../research/reviews/json/README.md) has the details, and what isn't noticed by what.
