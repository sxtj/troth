# 12. `&mut` parameters are copied in and out

**Decision.** A function may have `&mut` parameters. `Source.lean` defines a call as copying their places in, running the
function, and copying the final values out when it returns. A call whose `&mut` places overlap is refused. In `ensures`,
`old(x)` is the value on entry and `final(x)` the one on return, and a bare `x` is an error. The
[design](../design/MUTABLE_REFERENCES.md) compares this with four other models.

**Why.** Functions that change a struct had to return a copy, and the caller had to assign it. With this, contracts and proofs stay
as simple as for values: there is no heap, no lifetime and no frame condition for variables that aren't passed.

**How.** Core didn't change. The final values are more results of a core function, and the places are more variables that a
core call assigns. In the source tree, parameters by value come first and `&mut` ones last, and `vals` says how many
are by value. The theorems about runs now speak about the result and the final values together, and an
[audited run](0011-audited-runs.md) judges both when a call returns.

**Who refuses overlapping places?** The front end does, with `mut-overlap`. It isn't trusted with it: the lowering turns two
places into lists of core variables, and the type checker of core refuses a call that assigns one variable twice. So
the lowering needs no check of its own, and `trothck` rejects such a tree too. The exception is a place without any core
variables, such as an empty struct, for which nothing can go wrong. Since [decision 14](0014-elements-as-mutable-arguments.md), the
source semantics itself says which places are apart, the lowering checks it, and there is no exception.

**Where it differs from the design.** `Fn` stores the number of parameters by value and not of `&mut` ones, because then no
number is wrong and nothing is subtracted. There is no `distinct` in the lowering, for the reason above. There are two more
codes, `final-not-allowed` and `final-not-mut-param`.

**By reference.** That a pointer would do the same as the copies isn't proved. It is tested: `interp.rs` passes addresses,
`trothck` runs the copies, and the differential test compares the results, final values and contracts of random programs.

**Alternatives.** Returning the new value, as before, needs no feature, but hides which arguments change. A front end that
rewrites `&mut` to such functions would have kept the Lean side as it was, but the rewriting would be trusted.

**Costs.**

- The limit on the variables of a function counts a `&mut` parameter three times: entry, result and body.
- The caller knows only what `ensures` says about `final(x)`, also about fields that the function never touches.
- Both interpreters still copy. Until native code passes pointers, `&mut` saves no time.

**Not covered.** Elements of arrays (now [decision 14](0014-elements-as-mutable-arguments.md)), slices, fields of enum variants, and references that are stored or returned. An
[AI reviewer](../../research/reviews/mut/README.md) who wasn't the author found no soundness bug, and nobody independent has looked.

**Revisit** before native code passes pointers. That needs a theorem that both ways to pass agree, for `Source.lean` and
not only for the model in `research/models/MutRef.lean`.
