# More that `permutation` can prove

Status: 2026-12-30. **2 and 3 of the recommendation are built** ([decision 20](../decisions/0020-permutations-by-positions.md)), 4 isn't, as advised. [What came out differently](#what-came-out-differently) says where this page was wrong. The programs in
[research/models/permutation](../../research/models/permutation) back what it says about the time before. **Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

1. **Correct what we said.** The roadmap and three other pages said that a rotation or a sort that shifts elements can't be proved to be a permutation, and that this needs another rule in the checker. **That was wrong.** Both
   verified already, with a second array that only the proof reads.
2. **Let the search do more**: find the last step, so that `prove a == g;` isn't needed, and swaps of wide structs through a call. This changes only code that nobody has to trust.
3. **Add one rule to the checker, about an array of positions.** Then a merge can prove it too, and with it everything that says where each element came from. This changes the checker and its proof.
4. **Don't add `a[j := x]` to contracts.** It would only save the second array, and that one costs nothing in native code.

## What came out differently

- **`by p` isn't needed**, so there is no new syntax and the parser in Troth stays as it is. This page said that the search would have to try each array. But a program says `b[k] == a[p[k]]` anyway, in an invariant or a `prove`, and the search takes `p` from there.
- **The rule needs fewer conditions.** The length of `p` and of the columns after the first ones doesn't matter, since both `sel` and a row are 0 where an array ends. The proof goes through without them.
- **Why wide swaps took so long.** Each column needs a proof that two writes to it are the same as a swap. The search had the lemmas for all columns at once, and looked at all of them again in the proof of each. Now it takes one column after the other. 15 fields take 0.4 s instead of 1.8 s, and 20, 30 and 60 are found, in 0.7, 1.4
  and 6 s. 100 aren't.
- **A guess can be wrong.** The first array that looks right can be the wrong one: in the insertion below, `a[k] == old(a)[k]` for the rest of the array suggests `old(a)`, and not `g`. So a guess that fails is recognized, and the next one is tried. After four wrong facts the search stops, also if the fifth would be right.

## What works today

A swap of two elements, and so selection sort and insertion sort by swaps. Quicksort and heapsort only swap too, but nobody has tried them. A shift works like this, with `g` as the array in which the element is always somewhere:

```troth
fn rotate(a: &mut [i64])
    requires { a.len() > 0 }
    ensures { permutation(final(a), old(a)) }
{
    let x = a[0];
    let mut j: u64 = 0;
    let mut g = a;
    while j + 1 < a.len()
        invariant {
            j < a.len(), g.len() == a.len(), permutation(g, old(a)), g[j] == x,
            forall k in 0..a.len(): k != j ==> g[k] == a[k],
        }
        decreases a.len() - j
    {
        a[j] = a[j + 1];
        g[j] = g[j + 1];
        g[j + 1] = x;
        j = j + 1;
    }
    a[j] = x;
}
```

In `a`, the element `x` is missing during the loop, and another one is there twice. In `g`, it moves along by swaps, and those are found. At the end, both are equal, which the search finds from the invariant. [shift.troth](../../research/models/permutation/shift.troth) has this and
one step of an insertion sort, with the claim that the result is sorted: 95 obligations, or 93 without the two lines `prove a == g;` that were needed before.

`troth build` leaves `g` out, because only proofs read it. Without that, the two functions would copy an array once each. `troth run` and `trothck` do make the copy.

A merge works with an array of positions: [merge_sort.troth](../../examples/merge_sort.troth), 111 obligations.

## What doesn't work

| Program | Why |
|---|---|
| A sort that counts the values and writes each one that often | Nothing says which element came from where. The number of equal elements would have to be a term |
| Any of this with most enums, unless elements are swapped in place | Core doesn't know that the columns of the other variants are 0, and the rules need them to be equal |
| `swap(&mut a[i], &mut a[j])` with structs of 100 or more fields | The search takes too many steps |

## The new rule: an array of positions

A program can keep an array `p` that says, for each element of `b`, where in `a` it came from. If `p` names no position twice, `b` is a permutation of `a`:

```text
len(b) = len(a)
forall i in 0..len(b):  0 <= p[i] < len(a)  and  b[i] = a[p[i]]
forall i in 0..len(b):  forall j in 0..i:  p[j] != p[i]
----------------------------------------------------------------
permutation(b, a)
```

For tables, `b[i] = a[p[i]]` is there once for each column. In a program:

```troth
if i < mid && (j == a.len() || a[i] <= a[j]) { b[k] = a[i]; p[k] = i; i = i + 1; }
else { b[k] = a[j]; p[k] = j; j = j + 1; }
```

The invariant says the two `forall`s for `0..k`. After the loop, `permutation(b, a)` is found.

- **The reason is a small proof.** [Index.lean](../../research/models/permutation/Index.lean) had it for lists, in 43 lines. The rule of the checker is about terms and tables, and took 80 (`index_rows` and `Lemma.form_sound` in `Check.lean`).
- **`p` costs nothing in native code** if only proofs read it.
- **Each condition matters.** Forgetting `p[j] != p[i]` would make `1 1` a permutation of `1 2`. The proof in Lean can't pass then, and a test takes away each condition and has both checkers refuse the certificate.

## Swaps through a call

**Many fields.** [Solved for up to 60](#what-came-out-differently).

**Enums.** `final(p) == old(q)` says that both are the same variant with the same fields. It says nothing about the columns of the other variants. In every run they are 0, and [decision 18](../decisions/0018-core-compares-tables.md) left out telling core.
With a struct that imitates such an enum, and the zeros written into the contract by hand, the swap is found: 17 obligations ([zeros.troth](../../research/models/permutation/zeros.troth)). There are two ways to do that in the lowering, and I tried neither:

- Claim the zeros for every array of enums and every variable with an enum, as for lengths. Every program with enums gets more obligations.
- Lower `==` of two enums to the equality of all columns. No new claims, but whoever has to prove `==` has to prove more, and programs that verify today could stop doing so.

I wouldn't build either until a program needs it. The swap in place works, and both change the lowering and its proof.

## Alternatives to the rule

- **`a[j := x]` in contracts**, for "`a` with `x` at `j`". Then the invariant of a shift is `permutation(a[j := x], old(a))`, without a second array. The rules that exist are enough for its one step
  ([step.troth](../../research/models/permutation/step.troth), 31 obligations, with two hints). It changes `Source.lean`, the lowering and its proof, and doesn't help a merge.
- **Counting:** `permutation` as "every value is there equally often". Why3 has both, `permut` and the number of elements that satisfy a condition (`web_why3array`). Core has no such term, and would need one with a rule for each end of the range. For
  structs, the value is a whole row. That is the most work, and the most general.
- **A rule for shifting a range by one.** Handles a rotation without a second array, and nothing else.
- **Permutations of a part**, as `permut_sub` in Why3. Useful for recursive sorts, where each call orders its own range. Today, such a contract says `permutation` of the whole array and `forall` for what is outside. Nobody has missed it yet.

## Open

- Enums, as above.
- Two steps by positions, which need a `prove permutation(b, a);` in between.
- A `prove forall k in 0..b.len(): b[k] == a[p[k]];` is needed if the program says it in other words, as in `p[k] == n - 1 - k && b[k] == a[n - 1 - k]`. If that happens often, `by p` could write it.

## What was read

| Source | Read | Used for |
|---|---|---|
| `web_why3array` | The modules `Array`, `ArrayEq`, `ArrayExchange`, `ArrayPermut`, `NumOf` | Permutations of a part, exchange, counting |

No proof of Why3 was run, and its proof of an insertion sort wasn't read.
