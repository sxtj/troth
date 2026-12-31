# Sums, and what a text says, in contracts

Status: 2026-12-31. Only its author has read it. 1 and 2 of the recommendation are done, 3 and 4 are proposals. The programs in [research/models/sums](../../research/models/sums) verify today and back what the page says about today. Nothing in the language, the lowering or the checker has changed for it.
**Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

1. **Correct what we said.** The roadmap says that a contract can't say that some digits are those of a number, because it has neither sums nor recursion. **It can**, with one more array. The same goes for the sum over an array, and [prefix_sums](../../examples/prefix_sums.troth) has done that from the start. Done with this page.
2. **Prove what the text of the matching engine says**, that way. Done for what it writes: see [below](#the-matching-engine).
3. **If they cost too much in native code**, let `troth build` leave out results that nobody reads. It already leaves out arrays that only proofs read, inside of one function. This changes only code that is tested and not proved anyway.
4. **If they are in the way in contracts**, add one bounded loop to specifications, `iter`, and neither a built-in `sum` nor recursive `spec fn`s. That changes the meaning of programs, the lowering and the checker, so the owner decides.

## What works today: an array of the values in between

A sum, or the number that a text says, is computed one step at a time. A contract can't compute it, but it can say that each step is right, if something holds all the values in between:

```troth
/// `at[k]` is the number that the first `k` digits say.
spec fn says(text: [u8], at: [i64]) -> bool {
    at.len() == text.len() + 1 && at[0] == 0
        && (forall k in 0..text.len(): 48 <= text[k] && text[k] <= 57 && at[k + 1] == at[k] * 10 + (text[k] - 48))
}

fn digits(n: i64) -> ([u8], [i64])
    requires { 0 <= n }
    ensures {
        says(result.0, result.1), result.1[result.0.len()] == n,
        result.0.len() > 0, result.0.len() > 1 ==> result.0[0] != 48,
    }
```

**Does that say as much as a recursive definition?** Yes, if every value in between fits into an `i64`, because `text` allows only one `at`. [If one doesn't fit](#what-it-costs), there is no `at`. That can be proved in Troth, with a loop as the induction, which does nothing when it runs:

```troth
fn only_one(text: [u8], a: [i64], b: [i64])
    requires { says(text, a), says(text, b) }
    ensures { a[text.len()] == b[text.len()] }
{
    let mut i: u64 = 0;
    while i < text.len()
        invariant { i <= text.len(), a[i] == b[i] }
        decreases text.len() - i
    { i = i + 1; }
}
```

| Program | What is proved | Obligations |
|---|---|---|
| [digits.troth](../../research/models/sums/digits.troth) | Writing a number in decimal digits, without zeros in front. Reading one of up to 18 digits. That a text says one number only. That reading what was written gives the number back, up to 18 digits | 309 |
| [total.troth](../../research/models/sums/total.troth) | If one element falls by `n`, so does the sum of all, as long as no element and no sum gets negative | 48 |

`troth prove` found all of it without a `prove` in the programs. In `digits`, that 19 digits are enough takes 19 clauses, `len == 3 ==> rest[len] <= 9223372036854775`, because a contract has no powers either.

It works for whatever goes through an array in one direction and keeps a value of a fixed size: sums, counts, the largest element, checksums, and an automaton that reads a text, where `at` is an array of its states. A `spec fn next(state, byte) -> state` says one step. [Fletcher's checksum](../../benchmarks/programs/fletcher.troth) is one of these.

## The matching engine

[Its](MATCHING_ENGINE.md) contracts said nothing about text. Now `write` has one that says all that is written for a line, for the answer and for every trade. The text and its numbers are in one struct, with `at[k]` for the number that the digits right before byte `k` say, or 0 if there are none:

```troth
struct Out { bytes: [u8], at: [i64], len: u64 }

/// From `from` to `to` are a space and `n` in decimal digits, without zeros in front.
spec fn number(o: Out, from: u64, to: u64, n: i64) -> bool {
    from + 2 <= to && o.bytes[from] == b' ' && (forall k in from + 1..to: is_digit(o.bytes[k])) && o.at[to] == n
        && (from + 2 < to ==> o.bytes[from + 1] != b'0')
}
```

| | Before | After |
|---|---|---|
| Lines of the program | 602 | 783 |
| Obligations | 1,332 | 2,208 |
| `troth prove` | 2.5 s | 5.3 s |
| Native, 300,000 lines of input | 0.05 s, 2.2 MB | 0.09 s, 4.8 MB |
| Mutants that still meet the contract | 203 of 655 | 27 of 749, and they do the same as the original |

- **Two texts that meet the contract for the same trades are the same bytes.** [one_text.troth](../../research/models/sums/one_text.troth) proves that from the contract alone, in 684 obligations, and the test `matching_writes_one_text` checks it.
- **Reading is easier.** An automaton has a state of a fixed size, so the contract of `read` says what one byte does to it, in a `spec fn next`. [what_a_line_says.troth](../../research/models/sums/what_a_line_says.troth) proves with an array of the
  values in between that a line of up to 10^9 bytes is taken for an order exactly if it has the form of one, in 254 obligations. Here only the proof has the array, and the engine doesn't.
- **The native engine is slower**, by 0.04 s for 3 MB of input, because it fills `at` for every byte that it writes. It writes the same bytes as before.
- **`exists` was too much for the search.** The first version said that there are two places between the numbers of a trade. Now the function returns them, in an array `marks`.
- **Lemmas were needed**, for the first time in this program: that a line which was written stays when more is written. They are empty functions with a contract, or a loop.
- **`return` in a branch of a `match` helped**, because then the search needn't put the branches together.
- **What `step` does with all lines can't be said like that.** It would take an array with the book after each line, and a book has arrays in it.

## What it costs

- **Every value in between has to fit.** For 20 digits there is no `at`. In an `ensures`, that does no harm: the function has to return one. **In a `requires`, it makes the claim empty**, and nothing warns about it. The first version of `what_a_line_says.troth` said nothing about a line with a number above 2^63 - 1, and
  a [reviewer](../../research/reviews/text/README.md) wrote an engine that takes such a line for an order and met all of it. Now the values stop at the first number that is too large, and a function shows that every line has them. A recursive definition, or `iter`, has no such trap.
- **Memory and time when the program runs.** `at` takes eight bytes for each byte of text. `troth build` leaves out an array that only proofs read, but not one that a function returns.
- **A result that callers see.** The signature of `digits` has an array that is no use to anybody but a proof.
- **A change in the middle.** After `a[i] = a[i] - n`, all sums from `i` on change, so `total.troth` needs a loop. With a built-in sum, it would be one rule.
- **No sum inside of a quantifier.** "The rows of a table all have the same sum" needs an array for each row, and arrays of arrays don't exist.

## Alternatives

| | What is new | What it says without another array | Cost |
|---|---|---|---|
| **A. Arrays of values in between** | Nothing | Nothing | See above |
| **B. A built-in `sum(a, lo, hi)`**, as `permutation` is built in | A term in core, and about five rules: empty, one more element, a store inside, a store outside, and rearranged arrays | Sums. Not digits, checksums or automata | `permutation` is mentioned in 11 Lean files and 16 Rust files. A new term is in all of these and in everything about terms |
| **C. `iter(lo, hi, start, k, x: step)`** | A term with two bound variables, and three rules: empty, one more step, and equal steps give equal results | All of the above, if the value is one integer | More than B, because core has no term with a variable of its own yet: only `forall` has one |
| **D. Recursive `spec fn`s**, as Dafny, Verus and F\* have them | A table of functions, a measure for each, and a rule that unfolds a call | Everything | The most. A formula would mean nothing without the program that it belongs to, so every theorem about formulas gets another parameter, and the checker has to know that each function ends |

**Why C before D (inference).** `iter` ends by construction, as `forall` over a range does. `Spec.eval` stays a function that Lean accepts without a proof of termination, and a formula still has a meaning of its own. What it can't do is recursion into two parts, such as a claim about a tree. There, arrays with a number for each node have been enough so far, as in [the parser](FRONT_END_IN_TROTH.md).

**Why not B.** The reason to want this was text, and B doesn't help there.

I haven't built any of B, C and D. The costs are from reading the code.

## Open

- Whether an extra array should be marked in a signature, for example as `ghost`, so that a reader knows that no program needs it and the compiler can refuse to read it. That is a change of the language.
- The other two things that the engine missed: that a function doesn't change the length of an array, and parameters that only a contract needs. A mark `ghost` would answer the second.
