# 18. `permutation` of structs compares tables in core

**Decision.** Everything that [decision 17](0017-arrays-of-structs-are-columns.md) left out for arrays of structs is allowed now, except for arrays inside of elements: enums in elements, `[x, y]` with structs, `&mut a[i]` and
`&mut a[i].x`, and `permutation`. The first three change only the source language and its lowering. **`permutation` changes core and four rules of the checker.** `perm` compares two *tables*, which are lists of core arrays, their columns, and
no longer two arrays. An array alone is a table with one column, and everything about it is written and means the same as before. The owner agreed to steps 2 and 3 of [the design](../design/ARRAYS_OF_STRUCTS.md) on 2026-12-30.

**Why core has to change.** A claim about each column is too weak. `(1, 1), (2, 2)` and `(1, 2), (2, 1)` agree in each column, up to the order, and yet neither is a rearrangement of the other. So a sort of structs could prove that its result is sorted, and not
that it still has the same elements. A sort that mixes up the fields of two structs would have passed.

**What a table is.** Row `i` consists of element `i` of each column. The first column says how many rows there are, and what a shorter column doesn't have counts as 0 (`columnRows` in `Semantics.lean`). Columns of one array are always equally long, but terms are total, so
core needs an answer for the others too. I chose this one because it needs no condition anywhere else.

**The rules.** `permeq` needs an equality for each column, and equally many of them. `permtrans` is as before. `permlen` is about the first columns only. In `permswap`, both rows have to be inside of **every** column. That is the condition that is easy to forget: with the columns `1 2` and `5`, a swap
of rows 0 and 1 loses the 5. Lean proves the four rules (`Lemma.form_sound`). A test has the swap that is outside of the second column only, in both checkers.

**Enums in elements.** An enum becomes a column for each tag and those of all variants. The ones of the variants that an element isn't hold zeros. Otherwise two equal arrays would have different columns, and `permutation` would be wrong too. So the lowering only accepts elements in which every integer can be 0
(`Ty.zeroed`), as core does for variables. Every type that a program can write has a 0.

**`&mut a[i].x`.** Only the columns of that part are copied to temporaries, and stored afterwards. So `f(&mut a[i].x, &mut a[j].y)` loses nothing if `i == j`, and needs no proof that they are different. `a[i]` and `a[j].x` do, since one can be a part of the other. `clashes` in `Source.lean` says which.
A part without any integer is refused (`mut-place`), because nothing would check the index.

**`[x, y]`.** A fill with the first element, and stores of the others. The limit of 200 is for the integers in all elements together, because each becomes a variable.

**Alternatives for `permutation`.** One claim `perm` for each column, with one common order: core has no name for an order. One array with a code for each struct, such as `x * 2^64 + y`: no change to core, but products that our search handles badly, and a contract that no longer says what the
source does. Rows as values in core: [the design](../design/ARRAYS_OF_STRUCTS.md#alternatives) has the reasons against it.

**Costs.** The zeros of the other variants are true in every run, but core doesn't know about them. So two arrays of enums aren't found to be equal only because all elements are, and a swap of two enums by a function that is only known by its contract isn't found to be a permutation ([limitations](../../KNOWN_LIMITATIONS.md)).
The lowering could claim the zeros, as it does for lengths. That would be a `forall` over each array, for every parameter, result and loop, and for every enum outside of arrays too, so all programs with enums would get more obligations. I left it out.

**Not covered.** Slices, arrays in elements, and one as a parameter of `main`.

**Revisit** if a program needs to prove that a merge is a permutation. That would need another rule ([design](../design/PERMUTATIONS.md)). This page used to say the same of rotations and sorts by insertion. They can be proved with the rules above and a second array.
