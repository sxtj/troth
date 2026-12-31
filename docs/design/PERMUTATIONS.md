# More that `permutation` can prove

Status: 2026-12-30. **Nothing of it is built yet**, and only its author has read it. The owner left it to the author whether to go on. The author's decision: build 2 and 3 of the recommendation, and leave out what the page advises against. The programs in [research/models/permutation](../../research/models/permutation) back what it says about today.
**Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

1. **Correct what we said.** The roadmap and three other pages said that a rotation or a sort that shifts elements can't be proved to be a permutation, and that this needs another rule in the checker. **That was wrong.** Both
   verify today, with a second array that only the proof reads. Done with this page.
2. **Let the search do more**: find the last step, so that `prove a == g;` isn't needed, and swaps of wide structs through a call. This changes only code that nobody has to trust.
3. **Add one rule to the checker, about an array of positions.** Then a merge can prove it too, and with it everything that says where each element came from. This changes the checker and its proof.
4. **Don't add `a[j := x]` to contracts.** It would only save the second array, and that one costs nothing in native code.

If only one of them is built, take 3.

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
    prove a == g;
}
```

In `a`, the element `x` is missing during the loop, and another one is there twice. In `g`, it moves along by swaps, and those are found. [shift.troth](../../research/models/permutation/shift.troth) has this and
one step of an insertion sort, with the claim that the result is sorted: 95 obligations.

`troth build` leaves `g` out, because only proofs read it. Without that, the two functions would copy an array once each. `troth run` and `trothck` do make the copy.

## What doesn't work

| Program | Why |
|---|---|
| The same without `prove a == g;` | The search doesn't look for two arrays that are equal only because all elements are, if the goal is a `permutation` |
| Merging two halves into a new array, counting sort, removing gaps | The elements go to another array, and no swap leads from one to the other |
| `swap(&mut a[i], &mut a[j])` with structs of 15 or more fields | The search takes too many steps |
| The same with most enums | Core doesn't know that the columns of the other variants are 0 |

## The new rule: an array of positions

A program can keep an array `p` that says, for each element of `b`, where in `a` it came from. If `p` names no position twice, `b` is a permutation of `a`:

```text
len(p) = len(b) = len(a)
forall i in 0..len(b):  0 <= p[i] < len(a)  and  b[i] = a[p[i]]
forall i in 0..len(b):  forall j in 0..i:  p[j] != p[i]
----------------------------------------------------------------
permutation(b, a)
```

For tables, `b[i] = a[p[i]]` is there once for each column. In a program:

```troth
if i < mid && (j == a.len() || a[i] <= a[j]) { b[k] = a[i]; p[k] = i; i = i + 1; }
else { b[k] = a[j]; p[k] = j; j = j + 1; }
...
prove permutation(b, a) by p;
```

- **The facts can be proved already.** [merge.troth](../../research/models/permutation/merge.troth) merges two sorted halves, and proves that the result is sorted and every line above except the last: 52 obligations, at the first attempt.
- **The reason is a small proof.** [Index.lean](../../research/models/permutation/Index.lean) has it for lists, in 43 lines, without new axioms. It is **not** the rule of the checker. That one has to be about terms and tables, with columns of different lengths,
  and be proved in `Lemma.form_sound`.
- **`by p` says which array.** The search would otherwise have to try each one. It only helps the search: `trothck` sees a certificate with the rule and `p` in it.
- **`p` costs nothing in native code** if only proofs read it (**inference**: it was left out in `rotate`, and nobody measured `merge`).

**What changes:** a constructor of `Lemma` with its formula and proof in `Check.lean`, the reader in `Main.lean`, CORE.md, the copy of the rule in `crates/prover`, the search, and `by` in the parser. The meaning of programs stays the same, and so do the
certificates that exist. The parser in Troth needs `by` as well.

**What can go wrong:** forgetting `p[j] != p[i]`, or one of the two bounds. Each of them makes a false claim provable, for example that `1 1` is a permutation of `1 2`. The proof in Lean can't pass then, and each condition gets a test with a certificate that lacks it.

## Swaps through a call

**Many fields.** With ten times as many steps, structs with 15 and 20 fields are found, in 4.0 and 8.4 seconds, and one with 30 isn't. So a higher limit alone isn't the answer. Nobody has looked for the reason yet. The same swap in place is found with 250 fields, so the rules aren't the problem, and
whoever changes the search should start by comparing the two.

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

## Done when

- `rotate` and the insertion verify without `prove a == g;`.
- A merge sort in `examples/` verifies with `permutation` and `sorted`, without a trusted step.
- For each condition of the rule: a certificate that lacks it is refused by both checkers, and a program shows what would go wrong.
- All examples have the same number of obligations as before, and no more than a tenth more time.

## Open

Whether `prove permutation(b, a) by p;` is the best way to write it. `by` can be decided again without a change of the rule.

## What was read

| Source | Read | Used for |
|---|---|---|
| `web_why3array` | The modules `Array`, `ArrayEq`, `ArrayExchange`, `ArrayPermut`, `NumOf` | Permutations of a part, exchange, counting |

No proof of Why3 was run, and its proof of an insertion sort wasn't read.
