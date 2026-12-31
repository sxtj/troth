# 17. An array of structs is a list of structs, and one core array for each field

**Decision.** Arrays can hold structs and tuples that are made of integers and booleans. In `Source.lean`, such an array is a list of structs (`Val.rows`), next to the
arrays of integers, which didn't change. The lowering makes one core array for each integer in a struct, a "column". Core, its obligations, the checker and the
certificates are the same as before. The owner agreed to this step of [the design](../design/ARRAYS_OF_STRUCTS.md) on 2026-12-30.

**Why.** A contract about whole elements, such as `final(a)[k] == old(a)[k - 1]`, can't forget a field. With one array for each field it can, and nobody is told. Fields
can have their own types, and a function can take an element.

**Lengths.** The columns of one array are always equally long, and core doesn't know that. The lowering adds this claim to `requires`, `ensures` and invariants, and as a `prove` after an `if` or `match`. In all places but one it has to be proved for each
program. The one is `requires` of a function that nobody calls, such as `main` or a function of a library: there it is assumed, and a wrong claim could make a false contract pass. So
`Fn.pre_core` proves that it follows from the types of the arguments and the `requires` of the source. Without this proof, the change wouldn't be here.

**Leaving out columns.** `a[i].x` reads one column and drops the others with their bounds checks. That is right because they are equally long, so all of these reads fault or none. The first prototype decided this by looking at the core code, and
there `(a[i], b[i]).0` looks the same, although `b` can be shorter. It lost the bounds check of `b[i]`. Now the lowering looks at the source (`Exp.ofRow`), and the proof about it (`Exp.code_run`) covers it. `dropped` in
`tests/run/arrays_of_structs.troth` is the program that showed it.

**Which variables the claims are about.** Only those that exist outside of the branch or the loop. Core doesn't know that a variable is empty before its first assignment. So for one that is declared in a branch, the claim couldn't be proved on the other way. The first version made
it for all variables that a branch assigns, and so `match e { E::A(orders) => .., E::B => .. }` never verified. `Exp.sets` in `Lower.lean` says how this is found out. If it is wrong, a proof is lost, and nothing false is accepted.

**What is refused.** Since [decision 18](0018-core-compares-tables.md), only arrays in elements, elements without any integer or boolean, and one as a parameter of `main`. In this step, each with an error: elements with an enum or an array in them, or without any integer or boolean, and a literal `[a, b]` with structs (`array-element`); `&mut a[i]` and `&mut a[i].x` for an array of structs
(`mut-place`); one as a parameter of `main` (`main-params`); and `permutation` (`permutation-element`), because two arrays can be rearrangements of each other in each column and still not as a whole.

**Alternatives.** The front end could make the columns. That needs nothing in Lean, but then the meaning of `[Order]` would be in `tree.rs`, where only tests look at it. Core could get arrays
of structs of its own. That changes what everything else rests on, and it would still be possible later without changing what a program means. [The design](../design/ARRAYS_OF_STRUCTS.md#alternatives) compares them.

**Costs.** Obligations grow with the number of fields. In a function with very many branches, the claim about lengths isn't found ([limitations](../../KNOWN_LIMITATIONS.md)).

**Not covered.** That native code does the same is tested and not proved, as for everything else there.

**Revisit** if programs need arrays in elements.
