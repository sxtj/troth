# 13. No index in a contract may be out of bounds

**Decision.** `Source.lean` keeps the rule that `a[i]` out of bounds is 0 in a specification. The front end adds the condition
that it doesn't happen: to every clause of `ensures`, of an invariant and of `prove`, and for `requires` as a `prove` at
the start of the function, where all of `requires` is known.

**Why.** This was verified, although the function returns an index that doesn't exist:

```troth
fn find_zero(a: [u8]) -> u64
    ensures { a[result] == 0 }
{ a.len() }
```

The proof was right, but nobody reads the contract that way. Rattle has traps of the same kind, such as a division by zero
that gives 0 ([analysis](../../research/RATTLE_ANALYSIS.md)).

**How.** `inside` in `tree.rs` turns an expression into the condition that its indices are inside. The parts that `&&`, `||`,
`==>`, `if` and `match` don't need aren't looked at. A quantifier needs all values of its variable, also if an earlier
one already decides it, because that doesn't depend on an order. Contracts without an index give the same tree as before.

**Why not in `requires` itself?** There the condition would be one more assumption that nobody wrote. As a `prove`, it is
one more thing to show. So whatever is added has to be proved before anything may rely on it, and a mistake in `inside` can
miss an index or refuse a good program, but can't make `trothck` accept a claim that is false for the tree.

**Alternatives.** Evaluating contracts to an error in `Source.lean` would make the rule part of the theorems. It needs three
values for every formula there, and a change to the lowering, its proof and the statements, for something that the front end
can add. A warning would be cheaper, but agents and people skip warnings. Others have the same question: Dafny checks what it
calls well-formedness, with `&&` and `||` read from left to right, and Verus has `recommends`, which gives warnings. We saw
this in search results and didn't read their manuals.

**Costs.** 0 to 29 more obligations for each example and benchmark program, all proved without a change to any contract. The
search takes 1.0 to 2.5 times as long ([measurements](../../BENCHMARKS.md#from-d-to-e)). The first version added a condition for every use of an
index, so that a contract which uses one index 4096 times took more than 4 GB. A [review](../../research/reviews/indices/README.md) found
that. Now the same condition isn't added twice in a row, and what a chain of `&&` or `||` adds grows with its length. Thousands of
different uses, which nested spec functions can make, still take long ([limitations](../../KNOWN_LIMITATIONS.md)). If they need too much memory, there is no answer, so nothing
wrong is accepted. Nothing limits the time of the search.

**Not covered.** `decreases`, because a condition can't be added to a number. That a verified function with a measure
returns doesn't depend on what the measure reads.

**Revisit** if the source semantics gets partial specifications for another reason, such as sequences or maps.
