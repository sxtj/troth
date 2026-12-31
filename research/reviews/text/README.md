# Review of what the matching engine reads and writes

Reviewed at commit 2d64dc5, by an agent that hadn't seen the program before. "Observed" means that I ran it, "inferred" that I only read it. "Proved" means that `trothck` accepted it.

**In short:** the engine does what its description says, in everything that I tried. The contract of `write` allows one text, and that holds for the contract itself. But the other claim is only half true: `what_a_line_says.troth` says nothing about a line with a
number above 2^63 - 1. An engine that takes `B 99999999999999999999 5` for an order to buy 5 at 5 meets the same statements.

| | Severity | What | |
|---|---|---|---|
| 1 | Medium | "Exactly if" isn't proved for lines with a number above 2^63 - 1 | Proved, with a wrong engine |
| 2 | Low | "Reading what was written gives the number back" isn't shown for 19 digits. `total.troth` also needs that the later sums are at least `n` | Observed |
| 3 | Low | Nothing says which lines give no answer at all, and two documents leave out that `step` may answer anything | Proved, with wrong engines |
| 4 | Low | `one_text.troth` leaves out the lines `C` and `E`, and doesn't use the contract of `write` | Closed here, proved |
| 5 | Low | Two files still say that nothing about the text is proved, and there are other old words | Observed |

**Since then** (by the author of the reviewed commit, and read by nobody else): 1, 3 and 4 are closed with `capped`, `silent` and `twice`, which are now in `what_a_line_says.troth` and `one_text.troth`. `capped-long-number` and `weak-write-twice` were tried against the new files, and are refused. The documents are corrected as 1, 2, 3 and 5 say.
`wrong.py` is for commit 2d64dc5.

## 1. Medium: nothing is proved about lines with a very large number

`read_all` needs `is_out(o)`: an array of `i64` that has the number so far after each byte. The numbers in a contract have no limit, but the elements of an array do. So **for a line with a number above 2^63 - 1 there is no such array**, and `read_all` promises nothing.
[no_such_text.troth](no_such_text.troth) proves `1 > 2` from `is_out` and a price of 20 nines.

`long-number` in [wrong.py](wrong.py) uses that. After a price above 10^15 it counts four more digits, and then the line is an order with price 5. It changes `spec fn next`, `read`, and the invariant in `read_all`. Every `requires`, every `ensures` and every other `spec fn`
of the engine and of the proof stays. All 2,524 obligations are accepted:

| Lines | The engine | `long-number` |
|---|---|---|
| `B 99999999999999999999 5` | `E` | `A 1`, `R 5` |
| `S 5 2` | `A 1`, `R 2` | `A 2`, `T 1 5 2` |

The engine itself is right, because `next` says so to whoever reads it, and the test `matching` has such lines. What is too much are these words:

- `what_a_line_says.troth`: "understands exactly the orders that MATCHING_ENGINE.md describes, for a line of any length".
- MATCHING_ENGINE.md: "a line that is taken for one has that form and these numbers". The same in the commit message, in SUMS.md and the comment of the test ("exactly if"), in section 23 of the log ("leave no choice"), and in PROGRESS.md and ROADMAP.md ("which lines are orders").
- SUMS.md: "Does that say as much as a recursive definition? Yes". A recursive definition gives a number to every text. Here a text whose number doesn't fit has none, and whatever has `says` or `is_out` in its `requires` is empty for it. That belongs under "What it costs". In an `ensures`, it does no harm. The section in GUIDE.md should say it too: `sums` exists only if every sum in between fits. The rest of that section is right.

The other direction, `understands_new` and `understands_cancel`, has no gap: in a line with the form of an order all numbers fit.

**What I would change:** let the values stop at `LARGEST + 1`, only in the proof. `capped` in `wrong.py` does that: a function `text` shows that every line of up to `LONGEST` bytes has such an array, the rest of the proof stays as it is, and all of it verifies with the engine. With `long-number`
it doesn't (`capped-long-number`). Otherwise the documents have to name the limit.

## 2. Low: what the table in SUMS.md says about the two small programs (observed)

- **digits.troth**: `there_and_back` has `if text.len() > 18 { return n; }`. For numbers from 10^18 on, it returns `n` without reading anything. Without this line, it doesn't verify. "Of up to 18 digits" stands only behind "reading one", and belongs behind "gives the number back" too. The contract, `result == n`, is
  also met by the body `{ n }`, so the claim is in the body and not in the contract.
- **total.troth**: `take` also needs `0 <= n`, `n <= a[i]`, and `n <= sums[k]` for each `k > i`. For `[5, -100]` and `n = 3`, `requires` is false, though the result would be right. If no element is negative, this always holds. The table says "if one element falls by `n`, so does the sum of all".

The rest of the two rows is right: 309 and 48 obligations, every number from 0 to 2^63 - 1 is written without zeros in front, and a text says at most one number. SUMS.md says that `text` allows only one `at`. That is true, but `only_one` promises it only for the last element.

## 3. Low: wrong lines, and what `step` returns

MATCHING_ENGINE.md lists as not proved that `step` calls `read`, `apply` and `write` as it should, "and does nothing else to the book". These four verify, together with `what_a_line_says.troth`:

| Version | What it does wrong |
|---|---|
| `step-writes-nothing` | There is never an answer |
| `step-hides-errors` | A wrong line gives nothing instead of `E` |
| `step-small-letters` | `b 100 5` is an order |
| `step-forgets-the-line` | Each call forgets the part of a line that came before |

So the words cover them, but the only example there is about the book. The [older review](../matching/README.md) found the same about `step`, and its `planted.py` has the last one. ROADMAP.md ("The engine's contracts say now what is written for each line, byte for byte, and which lines are orders") and section 23 of the log
("What is proved now. For each line, what is written") say it without this limit. PROGRESS.md and HANDOFF.md have it, but PROGRESS.md needs the one from finding 1.

`two-returns` needs no change of `step`: its `next` takes a line of two carriage returns for an empty one, so it gives nothing instead of `E`. `read_all` doesn't say which lines have `kind == 0`, and that is what makes `step` silent. **What I would change:** a third
clause, `result.0.kind == 0 ==> result.2 == 0 && ends(o, 0)`. It verifies with the engine (`silent`), and with two carriage returns it doesn't (`silent-two-returns`). And one sentence under "Not proved" about what `step` returns.

For wrong lines that aren't silent, the contracts are enough: `not_an_order` in [one_write.troth](one_write.troth) proves from the contract of `apply` alone that `B`, `B 5`, `B 5 0`, `C`, `C 0` and so on leave the book as it was, and that the answer is one of those for which `write` gives `E`.

## 4. Low: `one_text.troth` is about less than its first line says

It takes "two texts that both meet the contract of `write`". But `one_order` repeats three clauses of that contract by hand, for new orders only, and nothing is about `Done::Nothing` and `Done::Cancelled`. So the test `matching_writes_one_text` doesn't
notice a weaker contract: `weak-write` has `true` for `Done::Nothing` there and writes `X 0` instead of `E`, and what the test proves first still verifies. **The claim is true:** `twice` in `one_write.troth` calls `write` two times from the same start, knows only its contract, and proves the same length and the same bytes for all that `done` can be. With `weak-write` it fails. It would be a good end for `one_text.troth`.

## 5. Low: old words in documents (observed)

- The head of `matching.troth`, lines 10 and 11: "How text becomes a `Line`, and what is written, is only tested."
- `examples/README.md`: "Not that it reads lines correctly, and not what it writes".
- PROGRESS.md has the 655 mutants of the program before this commit, next to the new number of obligations.
- MATCHING_ENGINE.md says that an input without a line feed writes nothing. The contract says that only for up to `LONGEST` bytes. A longer one gives `E` (inferred). No reader gives so much to one call.
- `planted.py` of the older review: `end-is-a-line` calls `write` with three arguments, and now it has four. So the type checker refuses it, and not the proof. The other 48 changes still fit and have the right types. The README there still says 50.

## What held

**One text (proved).** I looked for a second text through `marks`, `at` and `len`, and found none:

- `marks` is free in the contract, but the trades make it grow from one to the next, and the rest ends at `len`. So all of them are inside the text.
- Only `is_out` fixes the values of `at`, and it does so for all up to `len`. Each number has a byte in front that isn't a digit, so it starts at 0.
- `len` is where the last line ends. What is behind it in the array is free, and `step` doesn't return it.

That it is the text of MATCHING_ENGINE.md, I read clause by clause, and the runs below agree with it. `twice` gives `A 13`, `T 3 100 5`, `T 12 99 1`, and then nothing, `R 4` or `F 4`.

**Which lines are orders (tested).** [lines.py](lines.py) has the rules as two regular expressions and a small book in Python. No difference in 14,809 lines: 19 kinds of numbers in each place (none, 0, zeros in front, a sign, around 10^15, 2^63, 2^64 and 2^128), and seven short lines
with any byte put in, changed or removed at any place. That includes bytes from 128 on, tabs, spaces at the end, and carriage returns alone, twice and in the middle. As a control, it notices `long-number`, `two-returns` and `step-hides-errors`.

**Section 23 of the log (observed).** If `next` and `read` both take a tab for a space, or a space before the first digit, the engine verifies and `read_all` doesn't, as it says. The two that the author didn't try this way are a carriage return in the middle and a number that is too large, and
finding 1 is about such numbers.

**No contract is empty (observed).** `troth prove` warns that no sample satisfies `requires` for `take`, three functions in `what_a_line_says.troth` and five in `one_text.troth`. The first has an example in its file. [orders.troth](orders.troth) and `texts` in
`one_write.troth` call the others with real lines and two trades, which is proved and also runs. Both left sides in `read_all` come true there.

**The numbers.** 2,208 obligations, 473 and 207 for the two proofs, 783 lines, and 53 of 1,266 clauses with 21 in the engine are right.

## What I didn't look at

- The times and the memory of native code, and native programs at all. All runs are with `troth serve`.
- The mutants, and `MUTANTS` in SUMS.md. The five wrong ways to write in section 23 of the log: `twice` refuses every one that shows in the text.
- The part of SUMS.md about alternatives, with its counts of files.
- The book: `apply` and what is above it, which the [older review](../matching/README.md) covers. Whether `trothck` is right.
- I didn't run the tests in Rust. I proved the same files with `troth prove`.

## How to repeat it

From the root of the repository, with `troth` built and `TROTHCK` set to the path of `trothck` if it isn't found:

```sh
python3 tools/limit.py --seconds 900 4 python3 research/reviews/text/wrong.py target/release/troth          # all its programs, or name some
target/release/troth prove research/reviews/text/no_such_text.troth
python3 tools/limit.py --seconds 60 4 python3 research/reviews/text/lines.py target/release/troth examples/loops/matching.troth
```

I ran the programs of `wrong.py` one by one and not all at once. It leaves them in `target/work`. All of them verify except `capped-long-number`, `silent-two-returns` and `weak-write-twice`.
