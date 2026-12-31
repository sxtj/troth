# Review of the matching engine

Reviewed at commit 661bc34, by an agent that hadn't seen the program before. "Observed" means that I ran it, "inferred" that I only read it. "Proved" means that `trothck`
accepted it.

**In short:** the contracts of `order` and `cancel` say everything that they should, and I found no wrong behaviour. But no contract says that a line does to the book what
`order` or `cancel` would do, and the README of the examples and the head of the program read as if one did. The comparison with the second engine notices such mistakes, but it
never sends a piece of input without a line feed, and it misses 16 of the mistakes that I planted.

## What became of the findings

By whoever wrote the program, on 2026-12-30:

1. Changed as suggested. `act` is now `apply`, whose contract has `ordered` and `cancelled`, and `write`, which doesn't get the book. The contracts of `start` and `step` say more too: the first number is 1, and the next one never goes down. Of the ten versions in the table, only `act-hides-trades` and `act-invents-trades` still verify, which write something wrong. But `step` is still free: `step-empties-book` in `planted.py` empties both sides after each line, keeps the next number, and verifies. The test notices it. `unique.troth` proves that the
   contract of `apply` allows only one result too, and a test in `proofs.rs` runs it. The words say what isn't proved: how bytes become a line, that `step` calls `apply` for each line and does nothing else to the book, and what is written.
2. The test writes single bytes now, with a short wait after each, and one input of 20,000 lines from a file, which a native program reads in pieces of 65,536 bytes.
3. The test has these lines now. No input of a reasonable length shows `step-new-book-late` and `no-numbers-left`, but these two don't verify any more.
4. The test doesn't wait for single answers any more, so it can't hang there.
5. The limit is 10^9 bytes now, because with 10^12 a larger book didn't verify, and its comment says how much `step` is given. The document says when an answer comes. The head of the program and the line "From here on" are corrected.
6. Not changed. [ROADMAP.md](../../../ROADMAP.md#what-the-matching-engine-said) has the reason why no run kills most of these mutants.
7. The comment says so now. The copy stays.

The scripts ran again on the new version (tested by the author, not by the reviewer):

- Of the 50 changes in `planted.py`, the proof refuses 26 and the test notices 23. The last one, `empties-arrays-behind`, is harmless. Since the engine uses arrays of structs, the scripts have the new texts, and these three numbers are the same.
- On 2026-12-31, `read` and `write` got contracts about the text. Of 49 changes, the proof refuses 42 now, and the test notices the six others that aren't harmless. All six are in `step`, or in a constant that only `step` uses.
- `edges.py`: no difference in any of its inputs, also in pieces of 1 byte.
- `vacuous.py`: `prove 1 > 2;` is refused at all 169 places.

The contracts of `start` and `step` changed after `planted.py` had run. The three versions of the two that verified before were tried again, and `step-empties-book` is new.

## Findings

### 1. Medium: nothing says that a line does what `order` or `cancel` does (observed)

`act` decides what a line does to the book. Its contract never mentions `matched` or `lost_one`. These versions leave every contract and every `spec fn` as they are, and all of them verify:

| Version | What it does wrong | Against |
|---|---|---|
| `act-drops-orders` | Every order gets `E` and uses up a number. Nothing trades or waits | Number 8: "refused only for a reason: all of it if the numbers for orders have run out" |
| `act-cancel-empties` | `C 7` cancels order 7, and then everybody else. So does the line `C`, which gives `E` | "No other one changes", and a wrong line "changes nothing" |
| `act-cancels-another` | Each new order also cancels order 1 | Number 5: "Everything else in the book stays as it was" |
| `act-other-side` | `B` sells and `S` buys | Number 6: the most that a buyer pays becomes the least that a seller takes |
| `act-swaps`, `act-one-each` | Price and quantity change places, or the quantity is always 1 | Numbers 5 and 6 |
| `act-hides-trades`, `act-invents-trades` | No `T` is written, or all of them name order 1 | Numbers 4 and 5, for what is written |
| `step-new-book` | The book is empty again after every line | Number 5 |
| `start-at-5` | The first order is number 5 | "The first one is 1" |

The smallest two:

```diff
 fn act(..)
+    if l.a > 0 { b.next = b.next + 1; put_error(&mut o); return; }
     put_line(&mut o, b'A', b.next);
     let rest = order(..);
```

```diff
             Gone::Sell(p, qty) => { put_line(&mut o, b'C', qty); }
         }
+        b.buy.len = 0;
+        b.sell.len = 0;
         return;
```

Test `matching` in `serve.rs` notices all of them with its first input. So this is about words, not about a bug in the program:

- `examples/README.md` lists under "What is proved" that "nothing gets lost" and so on, about the program, and excludes only "that it reads and writes text correctly". Which function a line calls, and with what, is neither.
- The head of `matching.troth` says "What it does with the book is proved: see `order` and `cancel`". What these two do with it is proved.
- The design document excludes "reading and writing numbers and lines". It does add that a `step` that ignores its input would have the same contract.
- Number 8 has two halves. The second one, a full side, is in `matched`. The first one, no more numbers, is only a `requires` of `order`, and `act` promises only that `next` goes up.

What the two promise:

- `step`: the new state is valid. Nothing about the output, or about what the new state has to do with the old one.
- `act`: the book stays a book, there are at most 102 more lines of output of 70 bytes each, and what was written before stays. After a `C` line no order has that number. `next` goes up by one if the line is an order and there are numbers left, and else stays. If
  the line has another letter than `C` and `next` stays, the book stays too. For a `C` line, also a wrong one, nothing says that the other orders stay.

Numbers 1 to 3 do hold for the whole program: `valid` is in the contracts of `start` and `step`. That every state from one call fits the next is checked by `trothck` in `troth build`, not in `troth prove`, and `troth serve` evaluates `requires` before each call.

What I would change: a function `apply` between `order` and `act`, whose contract has `matched`, `lost_one`, "nothing happened only if there are no more numbers, or the line isn't an order, or
nobody has that number", and a function `write` that doesn't get the book. `apply.py` makes this version. It verifies with 1,398 obligations, and wrote the same as the second engine for the inputs of six seeds of the test. Then only `read`, `write`
and the few lines of `step` are left to the test. Otherwise, the words should say "`order` and `cancel`" instead of the program, and that `act` may call them wrongly.

### 2. Medium: the test of the cuts leaves out the hard ones (observed)

The document says "however it is cut, which is tested too". The test makes each piece longer until there is a new answer, so **every piece has a line feed**: 312 of 312. A line in three pieces is never tried.
Only one cut is between a carriage return and its line feed, and it is at `C 21`, which gives `E` either way. `troth serve` gives 1,024 bytes to a call, so there each piece has a line feed too. The test passes with each of these:

- `piece-without-end`: a piece without a line feed is forgotten. `B 1` and then `00 5` and a line feed gives `E`.
- `return-lost-at-cut`: a carriage return at the end of a piece is forgotten, so `B 1 1\r1`, cut there, is an order for 11 instead of an `E`.
- `return-then-cut`: a line whose carriage return ends a piece gives `E`.
- `longest-20000`: `step` refuses a piece of more than 20,000 bytes. The inputs of the test have up to 11,028 bytes, and a native program reads up to 65,536 at once.

The program itself did nothing wrong: an input of 27,114 bytes in pieces of 1 byte, of 1 to 3 and of 1 to 40, each written after the last one was read, gave the answers of the second engine (tested). `in_pieces` in `caught.py` waits until the pipe is empty instead of waiting for an
answer. With pieces of 1 byte it notices the first three, and 48 kB from a file show the fourth.

### 3. Low: wrong readers that the test accepts (observed)

All verify, and the test passes with each:

| Version | What it does wrong | A line that shows it |
|---|---|---|
| `largest-quantity` | Refuses the quantity 10^15 | `B 1 1000000000000000` |
| `zeros-in-quantity`, `zeros-in-cancel` | Refuses zeros in front there. The test has them only before a price | `B 1 0001`, `C 0001` |
| `long-line` | Refuses lines of more than 60 bytes | `B 1 ` and 99 zeros and `1` |
| `two-spaces` | Takes two spaces before the second number | `B 1  1` |
| `tab` | Takes a tab there | `B 1`, a tab, `1` |
| `two-returns` | Takes an order that ends with two carriage returns | `B 1 1\r\r` |
| `small-s` | Takes `s` for `S`. The test has only `b` | `s 1 1` |
| `bytes-from-128` | Takes bytes from 128 on for digits | `B 1 1` and the byte 255 |
| `nul-line` | Skips bytes 0 at the start of a line | the byte 0 alone |
| `no-numbers-left` | Says nothing, instead of `E`, when the numbers have run out | none: it takes 10^15 orders |
| `step-new-book-late` | Forgets the book after a million orders | none in the test |

The lines in `caught.py` notice the first nine rows. For `no-numbers-left`, the test could run copies of both engines with 4 as the largest number, as `edges.py` does. That limit is one constant in each.

### 4. Low: the test hangs if the program answers too little (observed)

With `forgets-the-line`, which drops an unfinished line before every piece, `read_exact` waits forever for an answer that doesn't come. I stopped it after 60 s. It should fail with a message instead, for example by reading in a thread with a time limit.

### 5. Low: what the document leaves open

- `step` answers `E` to a piece of more than 10^12 bytes and ignores what is in it. No reader gives so much to one call, so this can't happen, but the document says that the cut never matters. A comment at `LONGEST` says so in part.
- It doesn't say **when** an answer comes. The test needs it before more input is read, which is also what a user needs.
- The head of `matching.troth` says that `E` is for "a line that makes no sense". It is also for an order that isn't there, and for no more numbers.
- "From here on, only the lengths and the ranges of numbers are proved, and that the book stays one" is slightly too modest: see what `act` promises in finding 1.

I found no input for which the program, the second engine and the document disagree.

### 6. Low: `troth mutate` says little about `act` (observed)

It has 671 mutants for the file: 82 killed by a run, 181 that still meet the contract, and 408 unknown, among them all 81 of `act`. Its search stops after 1,000,000 steps, `troth prove` after 100,000,000. So a mutant can be "unknown" there and still verify: one that writes `B`
instead of `A` for a new order does. All survivors but two come after `cancel` in the file. These two are at `left == 0` in `trade`, where `<=` does the same.

### 7. Low: `place` is right, but its comment is true only on one disk (inferred for Linux)

Commit 594226a moves the program first and copies it only if that fails. The copy is still written by this process, so another thread can still start a child that holds it open. That matters if the temporary folder is on another disk than the
target, which is usual on Linux systems with `/tmp` in memory. `troth build` alone doesn't start the program, so it isn't affected, and the tests write only to the temporary folder. The comment "This process never opens the program to write it" should say "unless it goes to another disk".
Copying with `cp` would close the gap.

A moved file also keeps what the temporary folder gave it, such as its group on macOS or its label on SELinux, where the copy got those of the target folder (inferred).

## What held

**The contracts of `order` and `cancel` leave no freedom (proved).** `unique.troth` takes two results that both meet the contract, for any book and any order, and proves that they are the same: the book, the trades with what is left after each, and the answer.
Only what is in the arrays beyond `len` and `count` can differ, and nothing reads that. So whatever stands in the bodies of these two and below: if it verifies against these contracts and returns, `order` and `cancel` do what they do now. A wrong version of them can't verify, unless the present one is wrong too. This says nothing about `act`, see finding 1. `trothck` accepts all 1,937 obligations. As a control,
the same claim about whole arrays is refused. That a function returns isn't part of a contract: `troth prove` reports it, and the test in `proofs.rs` asks for it.

One by one: number 1 is `sorted`, 2 is `distinct`, `is_side` and `apart`, 3 is `apart`, 4 is `by_priority` and `taken`, 5 is `adds_up`, `taken` and `has_new`, with the place behind those of the same price from `sorted`, 6 is `by_priority`, 7 is in `matched`, and the second half of 8 too. Cancelling is `lost_one`
and `is_absent`.

**Wrong engines that don't verify (observed).** 15 changes in `trade`, `insert`, `submit`, `order` and `cancel`: the last come first served, the sellers gone when a buyer is cancelled, a lost unit, a worse price for what waits, a full side at 99, a refusal without saying so, one number twice, the number of another order, a trade of nothing, a smaller quantity than was taken, a wrong partner,
the price of the new order, stopping after one trade, cancelling the neighbour, and a wrong quantity in the answer. Each was refused in the function that I changed, so these alone would say little about `order`. That is why I wrote `unique.troth`. A version that writes rubbish beyond `len` verifies, and does no harm.

**No contract is empty (observed).** `prove 1 > 2;` at 165 places, after nearly every statement and at the start of nearly every block: refused at each. Each `requires` is proved at each call, `start` gives what `step` needs, and the runs come to every function, so every `requires` can be true. The warning
"no sample satisfies `requires`" is harmless here. The case without numbers was reached with a copy that has only four.

**The same as the second engine (tested, with native programs).**

| Input | Size |
|---|---|
| All sequences of 1 to 5 orders and cancels, with 3 prices, 2 quantities and 2 places on each side | 7.2 million lines |
| Random orders, 2 places | 400,000 lines |
| All lines of up to 7 bytes from `B`, `C`, space, `0`, `1`, carriage return, `x` | 960,800 lines |
| 7 lines with one byte added, removed or changed to any other | 20,866 inputs |
| Prices, quantities and numbers around 10^15 and 2^64, lines of up to 200,000 bytes | 500 lines |
| Only 4 numbers for orders, 2 places | 4,000 inputs |

**The test notices (observed)** 16 of the planted mistakes: the ten of finding 1, a `read` that refuses every line, and five in the text part (price and quantity in the wrong order in `T`, a wrong digit, `R` for `F`, an unfinished last line that counts, and the one of finding 4). A price of 0 is refused by the proof.

**`place` (observed on macOS).** To the same disk and to another one: a new file, an existing one with another hard link, a program that is running, a symbolic link (which is replaced, as before), a folder, a name that ends with a slash, a missing folder and a folder that can't be written. The new program ran each time, or there was an
error with exit code 2 and the old file stayed. No `.troth-` file was left. The tests `checker`, `native` and `serve` pass.

**The other half of 594226a (read).** `write_script` in `checker.rs` lets a shell write the script, and waits for its end. This process never has the file open, so no child can inherit it. All three scripts in the tests go through it.

## What I didn't look at

- `trothck`, the proofs in Lean, the native printer and the runtime, except for how input is read.
- Linux. "Text file busy" wasn't reproduced.
- Speed and memory of the engine, and books near 100 orders beyond what test `matching` does. The exhaustive runs have 2 places on each side.
- Whether prices, times and answers are what a real exchange wants.

## The scripts

All run from the root of the repository, through `tools/limit.py` as each says at its top, and write to `target/work`. They need `target/release/troth`.

These versions run on the program as it is now, not on the reviewed commit:

- `unique.troth`: the proof that the contracts leave no freedom. The part about `apply` came later.
- `planted.py`: the wrong versions, whether they verify, and whether the test notices them.
- `edges.py`, `second.rs`: the comparison with the second engine.
- `vacuous.py`: `prove 1 > 2;` everywhere.
- `place.sh`: finding 7, on macOS.

`caught.py`, which tried the additions to the test, and `apply.py`, the proposal of finding 1, are left out, because both are in the test and in the program now.
