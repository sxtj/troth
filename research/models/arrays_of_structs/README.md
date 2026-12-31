# Models for arrays of structs

For [the design](../../../docs/design/ARRAYS_OF_STRUCTS.md), 2026-12-30, from before arrays of structs were built. Nothing here is part of Troth, and nobody but the author has reviewed it. See also [Columns.lean](../Columns.lean), which proves
that columns stand for an array of structs: reading, storing, filling, equality and lengths.

| File | What it is |
|---|---|
| `columns.troth` | [The matching engine](../../../examples/loops/matching.troth) as it is today, lowered by hand to one array for each field. `troth prove` accepts it, 1,312 obligations, and the native program writes the same as the engine for the 1,000,000 lines of `benchmarks/native/orders.py` |
| `fields.py` | Prints one function for structs with N fields, to see what a field costs |
| `branches.py` | Prints one function with many branches, to see when equal lengths are no longer found |
| `chains.py` | The same with a real array of structs |
| `prototype.diff` | `Source.lean` and `Lower.lean` with arrays of structs. They compile. The proofs aren't adapted, so nothing about them is proved. **It is wrong**: `(a[i], b[i]).0` loses the bounds check of `b[i]`. The real lowering doesn't |
| `prototype.lean` | Runs three programs in both semantics of the prototype and compares. Its first lines say how |
