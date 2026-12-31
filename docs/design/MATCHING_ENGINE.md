# The matching engine

Status: built, 2026-12-30, as [matching.troth](../../examples/loops/matching.troth).

An exchange for one thing: orders to buy and sell come in, and trades go out, by price and then by time. It is the first larger program that isn't
a compiler, and what hurts in writing it decides what the language gets next.

## What it does

`troth serve` or a native program reads lines and answers with lines. Text, so that a person can try it.

| In | Meaning |
|---|---|
| `B 100 5`, `S 100 5` | Buy or sell 5 for at most, or at least, 100 each |
| `C 7` | Cancel order 7 |

| Out | Meaning |
|---|---|
| `A 7` | The order is number 7. The first one is 1, and both sides count together, so numbers also say who came first |
| `T 3 100 2` | It trades 2 with order 3, for 100, which is the price of order 3 |
| `R 3` | 3 of it are left and wait in the book |
| `F 3` | 3 of it are left, and 100 orders wait on its side already, so they are gone |
| `C 3` | The order is cancelled, and 3 of it were left |
| `E` | The line makes no sense, there is no such order in the book, or there are no more numbers for orders |

- A line ends with a line feed. One carriage return directly before it is ignored, and so is a line without anything else. What comes after the last line feed isn't a line, and is ignored
  when the input ends. Lines out end with a line feed alone.
- `B` and `S` have two numbers and `C` has one. The letter is the first thing in the line. Before each number is exactly one space, and nothing comes after the last one. A number has only digits, and is from 1 to 1,000,000,000,000,000 (10^15). Zeros in front are allowed.
- A line that breaks one of these rules gives one `E`, however long it is, and changes nothing.
- An order to buy or sell gives `A`, then its trades, then `R` or `F` if something is left. All of these orders use up a number. After 10^15 of them there is none left, and an order gives only `E`.
- An order that waits keeps its place when a part of it trades.

## Data

One side of the book is an array of orders and a length. An order has what is wanted (`key`), its number (`id`), and how much is left (`qty`). `key` is the
price for orders to buy, and minus the price for orders to sell. So **the best order has the largest key on both sides**, it is the last one, and one piece of code does
both sides. A buyer and a seller agree if the sum of their keys is at least 0.

At first, an order was three arrays of `i64`, because arrays couldn't hold structs. Since that changed, every contract about the book speaks of whole orders. The program writes the same for
the 1,000,000 lines of [orders.py](../../benchmarks/native/orders.py) as before.

## What is proved

About the book, before and after every line:

1. **Sorted.** Of two orders of one side, the later one in the array has a better price, or the same price and a smaller number.
2. **No order is there twice**, on one side or on both. Every one has something left, a price in range, and a number below the next one that will be given.
3. **Nobody waits who could trade**: the best buyer and the best seller don't agree.

About an order that comes in:

4. **By price and time.** Its trades are with the best orders of the other side, in this order, without leaving one out. All but the last take everything that the other one had left.
5. **Nothing gets lost.** Everything else in the book stays as it was. Each trade takes from the waiting order exactly what it says. After each trade, what is left of the new order is what
   was left before it, less the trade. What is left in the end waits in the book, behind those with the same price, except in number 8.
6. **No trade is worse than the limit** of either of the two. It has the price of the one who waited.
7. **It doesn't stop too early.** If something is left, nobody on the other side would agree.
8. **It is refused only for a reason**: all of it if the numbers for orders have run out, and what is left if its side of the book is full.

About cancelling: that order goes, no other one changes, and the answer says how much was left. It fails only if no order in the book has that number.

1 to 3 are in the contract of `step`, so they always hold. The rest is in the contract of `apply`, which takes a line that was read (a letter and two numbers) and changes the book. That contract **allows only one
result**: two books, lists of trades and answers that meet it for the same line are the same. A [reviewer](../../research/reviews/matching/README.md) had the idea, and proved it in Troth for `order` and `cancel`. The test
`matching_has_one_result` checks that proof, for `apply` too. So an engine that meets the contract does what this one does.

Since 2026-12-31, the contract of `write` says **what is written** for a line, byte for byte: the letter, the spaces, the numbers in decimal digits without zeros in front, and the line feed, for the answer and for every trade. It allows only one text, which
the test `matching_writes_one_text` proves. The contract of `read` says what each byte does to the line so far, and [a proof](../../research/models/sums/what_a_line_says.troth) shows that this
understands exactly the orders described above: a line that is taken for one has that form and these numbers, and what has the form is taken for it. An empty line gives no answer, and no other line does that. This holds for lines of up to 10^9 bytes. The contract of `step` says that an input without a line feed writes nothing and leaves the book as it is, up to 10^9 bytes. A longer input in one piece gives one `E`, and neither runner makes one.

**Not proved**, only tested against [a second engine](../../crates/troth/tests/engine/mod.rs), which an agent wrote from this description without seeing the program: that `step` calls `read` for each byte, `apply` and `write` once for each line, and does nothing else to the book. A `step` that empties the book after each line would have
the same contract, and so would one that never answers. To say more, `step` would need an array with the book after each line, and a book has arrays in it, which an element of an array can't. A contract can only speak of the sum over an array with [a second array](SUMS.md), so number 5 speaks about what is left after each trade, as reports of real exchanges do.

The input comes in pieces that are cut anywhere, so the state has the part of a line that was read. The same input has to give the same output however it is cut, which is tested with pieces of 1, 1,024 and
65,536 bytes. The answer to a line comes before more input is read.

## Left out

Several things to trade, owners of orders, orders that never wait, changing an order, and prices with a point. None of them would show something new about the language.
