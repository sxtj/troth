# 20. An array of positions proves a permutation

**Decision.** The checker has one more rule, `permindex`. If row `k` of `A` is row `p[k]` of `B`, and `p` names no row twice, `A` is a permutation of `B`. So a merge can prove that it loses nothing, and so can whatever else says where each element came from
([merge_sort.troth](../../examples/merge_sort.troth)). [CORE.md](../specification/CORE.md) has the statement, and Lean proves it (`Lemma.form_sound`). The meaning of programs, their trees and their obligations are the same as before.

**What it asks for.** Both tables have equally many rows and columns, every `p[k]` is a row of `B`, each column of `A` agrees with the same one of `B` at `p[k]`, and no two rows below the length are named alike. Without any one of these, a false claim can be proved. A test takes away each of them, and
both checkers refuse the certificate.

**What it doesn't ask for.** How long `p` is, and how long the columns after the first ones are. [The design](../design/PERMUTATIONS.md) expected conditions for both. `sel` is 0 where an array ends, and so is a row, so the equalities already say what is needed. The rule for a swap has to look at every column
because a store outside of an array does nothing, and that isn't what a read there does.

**No new syntax.** The design had `prove permutation(b, a) by p;`, so that the search doesn't have to try every array. It doesn't: `p` is in what the program has to say anyway, `b[k] == a[p[k]]`, in an invariant or a `prove`. The search looks for that. All programs that we tried are found without `by`, which would have
been a word in the language, in both parsers and in every document, for nothing that can't be said today.

**Review.** [Nothing false got through](../../research/reviews/permutations/README.md). The search missed a few proofs, most of which it finds now.

**Costs.** One constructor, its proof of about 80 lines, and its copy in the search. The array `p` and what is written to it don't appear in native code, if only proofs read it.

**Not covered.** Elements with most enums. `==` says nothing about the columns of the variants that an element isn't, and the rule needs those too ([limitations](../../KNOWN_LIMITATIONS.md)). Counting, where nothing says which element came from where.

**Revisit** the syntax if programs often need a `prove b[k] == a[p[k]]` only for this.
