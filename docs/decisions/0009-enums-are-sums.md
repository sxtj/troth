# 9. Enums are binary sums in the source tree

**Decision.** The source tree gets one new type, `sum a b`, with `inl`, `inr` and `case`. An enum becomes a balanced tree of
sums over tuples. The lowering to a tag and the fields of every variant is part of `trothck`, and proved.

**Why not flatten in the front end?** `tree.rs` could print a tag and fields as a tuple. Then the theorems would say
nothing about enums, and the encoding, which is easy to get wrong, would be trusted. That is what
[7](0007-lowering-is-proved.md) removed.

**Why binary?** One type with two cases keeps the definition in `Source.lean` and every proof small. An enum with a list of
variants would need an induction over lists in each of them. The split into halves is done by the front end, and is
tested only. It keeps the number of tags on the way to a variant logarithmic.

**In core**, the side that isn't there holds zeros and empty arrays. So every core variable always has a value of its
type, and there is only one way to write a value, which the theorem about runs needs. Equality looks at the tag first,
so contracts don't depend on this. The proof doesn't give any meaning to the side that isn't there.

**Names in patterns.** In Rust, `None` in a pattern is the variant if it is in scope, and a new variable that takes
everything if it isn't. We never have that question: a variant is always written `Enum::Variant`, a name alone is always
a new variable, and it is an error if some enum has a variant with that name.

**Costs.**

- A variable for every field of every variant. A `match` on more than two variants copies what is left of the
  enum into new variables.
- The body of a `_` arm is copied for each half of the enum that it covers. A limit on the size of the
  tree keeps nested ones from exploding.
- No nested patterns, literals or guards, and no recursive types. Those need a heap.

**Revisit** when a construct needs recursive types, or if the copies show up in proof times.
