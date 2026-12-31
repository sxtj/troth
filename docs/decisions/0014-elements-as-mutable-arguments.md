# 14. Elements of arrays as `&mut` arguments

**Decision.** `&mut a[i]` is allowed. A call evaluates each index once, in textual order with the arguments by value. Then every
such element has to exist, or the fault is `bounds`, and then any two elements of one array have to be different ones, or
the fault is `assert`. Both come before the function is entered. `Place.check` in `Source.lean` says this, so it is part of what a call
means. An array together with its own element is refused (`mut-overlap`), for every index, and so are two equal literals.

**Why.** `swap(&mut a[i], &mut a[j])` is common, and without it, the caller has to copy the elements to variables and back. That
`i != j` depends on values, so no type checker can decide it. Here it is one more thing to prove, and an unverified program stops
instead of losing one of the two writes.

**How.** The tree gets a place `(elem p i)`, where `i` is a variable that holds the index. The front end adds one for each index.
The lowering copies each element to a new core variable, prints an `assert` for each pair with the same array, calls, and
stores the elements back. Core didn't change, and neither did the lowering of a call without elements, so older programs give the same
core program and certificates (compared for all 26 in `examples/`, `tests/run/` and `benchmarks/programs/`). `source_run` covers the
new calls.

**Who refuses overlapping places?** Until now, core did, because a call can't assign one variable twice. With elements, that
isn't enough: `f(&mut a, &mut a[0])` assigns `a` and a new variable. Now `apart` in `Source.lean` says which places a
call can have, and the lowering asks it. If it didn't, the proof of `source_run` would fail, because such a call is `stuck` in the
source and a lowered program never is. `apart` also refuses a place that holds the index of another one, which the store after
the call would read. The compiler never prints that, nor a part of a tuple of places such as `(fst (pair (var 1) (var 0)))`, which `trothck`
accepted before and now refuses. It also notices overlaps of places without any integer inside, which
[decision 12](0012-mutable-parameters.md) left open.

**Alternatives.** The front end could rewrite the call to copies, an `assert` and stores. That needs no change in Lean, but then
nothing that is proved would notice if the `assert` is missing. A place could hold any expression as its index, but then reading a
place can fault and change variables. Allowing `i == j` and keeping the last write, as for two assignments, would give a pointer
in native code another meaning than the copies. `swap_at(&mut a, i, j)`, an ordinary function, does allow `i == j`.

**Costs.**

- A pair is compared even if both indices are literals. That is one trivial obligation.
- Two elements of one array need an obligation each time, so n of them need n(n-1)/2. A call can have 32 elements at most
  (`list-too-long`). With 200, there would be 19,900 obligations, each with all earlier ones as hypotheses.
- `if i != j { .. }` around the call is often needed, as in `examples/array_ops.troth`.

**Not covered.** Slices, such as `&mut a[1..5]`, and elements of arrays of structs, which came later ([decision 17](0017-arrays-of-structs-are-columns.md)). That passing a
pointer to the element does the same as copying is tested and not proved, as for other places.

**Revisit** with slices, where two ranges have to be apart, or if arrays of structs come, where a path can go on after the index.
