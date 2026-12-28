# 4. Values first, references later

**Decision.** Version 0.1 has integers, booleans, arrays, structs and tuples, all with value semantics.
There are no references, so there is no aliasing. Core has only integers and arrays of integers; the
compiler flattens the rest.

**Why.** Both reference projects have an unsound or partly manual corner here: Blood's ownership checker
accepts some unsafe programs, and Rattle needs handwritten proofs for raw pointers. A sound fragment
without aliasing gives a base to extend. The step after this is `&mut` parameters as "value in, value out",
which is how Aeneas and RustHornBelt give borrows a functional meaning.

**Given up.** Speed. Copying arrays is only acceptable while there is no native backend.

**Revisit** when the ownership phase starts. The rule is that a borrow must have a proved translation to
the value semantics before the type checker accepts it.
