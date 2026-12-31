# Source trees

Status: normative for the text format. The meaning is defined by `formal/Troth/Source.lean`; if this page disagrees
with it, that file wins.

A source tree is a typed Troth program with every name resolved and every type spelled out. `troth tree FILE` prints
it. `trothck` reads it, lowers it to [core](CORE.md) and checks it there, and the theorems `source_sound`,
`source_claims` and `source_total` say what that means for the tree. The step from the text of a program to its tree is trusted.

## Text format

S-expressions, with the atoms of [CORE.md](CORE.md): `N` is a natural number and `I` an integer.

```
ty    ::= unit | (int I I) | (arr I I) | (rows ty) | (pair ty ty) | (sum ty ty)
exp   ::= unit | I | (var N) | (pair exp exp) | (fst exp) | (snd exp)
        | (inl ty exp) | (inr ty exp) | (case ty exp place place exp exp)
        | (OP I I exp) | (cast I I exp) | (CMP exp) | (not exp) | (len exp) | (idx exp)
        | (fill I I exp) | (collect I I exp) | (pick (N*) exp) | (row exp) | (fillrows ty exp) | (collectrows ty exp)
        | (and exp exp) | (or exp exp) | (ite ty exp exp exp) | (seq exp exp)
        | (assign place exp) | (store place exp) | (storerow place (SIDE*) exp) | (loop exp spec (dec spec)? exp)
        | (ret ty exp) | (assert exp) | (prove spec) | (call N exp place) | (at N exp)
OP    ::= add | sub | mul | div | mod
CMP   ::= le | lt | eq
SIDE  ::= 0 | 1
place ::= unit | (var N) | (fst place) | (snd place) | (pair place place) | (elem place N (SIDE*)?)
spec  ::= unit | I | (var N) | (old N) | result | (bound N) | (arg N)
        | (pair spec spec) | (fst spec) | (snd spec) | (inl spec) | (inr spec) | (case spec spec spec) | (OP spec spec) | (len spec) | (idx spec spec) | (row ty spec spec)
        | (CMP spec spec) | (same spec spec) | (perm spec spec)
        | (not spec) | (and spec spec) | (or spec spec) | (imp spec spec) | (ite spec spec spec)
        | (all spec spec spec) | (app spec spec)
fn    ::= (fn NAME (params ty*) (muts ty*) (locals ty*) (ret ty) (req spec) (ens spec) (dec N spec)? exp)
prog  ::= (program fn*)
```

- **Values.** A struct or tuple is a nested pair that ends in `unit`: `(a, b)` is `(pair a (pair b unit))`. Component
  `i` is `fst` after `i` times `snd`. A `bool` is an integer from 0 to 1, and as a condition any integer but 0 is true.
- **Arrays.** An `(arr LO HI)` holds integers from `LO` to `HI`. A `(rows T)` is an array of structs, tuples or enums of type `T`, which is
  made of integers only, with `pair`, `sum` and `unit`, and has at least one integer or `sum`. `trothck` refuses any other `T`.
- **Sums.** A value of `(sum A B)` is a left value with an `A` inside, or a right value with a `B`. An enum is a tree of
  sums with one variant at each leaf, as the tuple of its fields. The variants are split in half, and if their number is
  odd, the right half is larger: `A`, `B` and `C` are `(sum A (sum B C))`. An enum with one variant is only the tuple.
  `(inl B a)` is a left value and `(inr A b)` a right one, with the type of the other side.
- **`(case t e p q a b)`** evaluates `e`. If it is a left value, it puts what is inside at `p` and goes on with `a`, and
  otherwise at `q` and with `b`. `t` is the type of both, as in `ite`. A `match` with more than two variants is nested,
  with extra variables for what is left. If a `_` takes variants from several halves, its body is there several times.
- **Statements** are expressions with the value `unit`. A block is a `seq`, which has the value of its last part.
- **Operations** take one value. Those with two operands take a plain pair: `a + b` is `(add LO HI (pair a b))`, where
  `LO` and `HI` are the range that the result must fit, `a[i]` is `(idx (pair a i))`, `[e; n]` is
  `(fill LO HI (pair e n))` and `a[i] = v` is `(store a (pair i v))`. `(collect LO HI t)` is an array of the components
  of the tuple `t`, at least one. `(pick (i j ..) t)` is a tuple of the components `i`, `j`, .. of `t`, for struct
  literals that give the fields in another order.
- **Arrays of structs** have operations of their own. `a[i]` is `(row (pair a i))`, and `a[i].x` takes a part of that with `fst` and `snd`. `[e; n]` is
  `(fillrows T (pair e n))`, and `[a, b]` is `(collectrows T (pair a (pair b unit)))`, with at least one element. `a[i].x = v` is `(storerow a W (pair i v))`, where `W` is the way from the struct to the field: 0 goes to the first part of a pair
  and 1 to the second, so the second field is `(1 0)`. `a[i] = v` has the way `()`. The part there needs at least one integer or `sum`. A way can't go into a `sum`. `len`, `same`, `perm`, `assign`, `(elem p N)`
  and calls take both kinds of arrays.
- **Variables** are numbered in each function: first the parameters by value (`params`), then the `&mut` parameters
  (`muts`), then the others (`locals`). The variable of a quantifier has a number too, with
  the type `unit`.
- **`(ite t c a b)` and `(ret t e)`** say in `t` which type the whole expression has where it stands. For a `ret` that
  is any type, because the code after it doesn't run.
- **`(call f e p)`** evaluates `e`, the tuple of the arguments by value, and then reads the place `p`, a tuple with one
  place for each `&mut` parameter. When the call returns, their final values are written to `p`, and the result is the
  value of the whole expression. The types in `p` must be those of the parameters, with the same ranges. No two places
  in `p` may overlap: `trothck` refuses the program.
- **`(elem p N)`** is the element of the array at `p` whose index is in variable `N`, and **`(elem p N W)`** is the part of it at the way `W`, as in `storerow`: `&mut a[i].x`. `W` is `()` for an
  array of integers, and the part needs at least one integer or `sum`. Only the places of a call can be one. Before
  the places are read, every element has to be inside of its array, or the fault is `bounds`. Then the indices of any two elements
  with the same `p` have to differ, or the fault is `assert`, unless they are for parts that are apart: neither way is the beginning of the other. An array and its element overlap, and so do an element and
  the variable `N` with its index. The compiler makes a variable for each index, and assigns it inside of `e`, where the argument stands:
  `f(x, &mut a[i], y)` is `(call f (pair x (seq (assign (var N) i) (pair y unit))) (pair (elem a N) unit))`.
- **A function returns** its result and the final values of its `&mut` parameters, which are what their variables hold
  at that time, also after a `ret`.
- **`(at N e)`** says that `e` is at source position `N`. It has no other meaning.
- **In `req` and a function's measure**, `(var N)` is a parameter's value on entry. So it is in `ens` for a parameter by
  value, but for a `&mut` parameter it is the final value there. Elsewhere it is the current value. `(old N)` always is the
  parameter's value on entry.
- **`(all lo hi p)`** is true if `p` holds for every integer from `lo` up to but not including `hi`. In `p`, `(bound 0)`
  is that integer, and enclosing quantifiers are `(bound 1)`, and so on.
- **`(case a p q)`** in a specification is `p` if `a` is a left value, and otherwise `q`. Either sees what is inside as
  `(arg 0)`, and enclosing cases as `(arg 1)`, and so on.
- **`(app f a)`** is a call of a `spec fn` with body `f`. The body sees `a`, the tuple of its arguments, as `(arg 0)`
  outside of its own cases. It sees nothing else from outside, not even quantifiers.
- `(dec N spec)` in a function is a rank and a measure, as in core.

- **`(perm a b)`** is true if `b` has the elements of `a`, each equally often, in any order. For `(rows T)`, these are whole elements. Both arrays have the same `T`, but the ranges in it can differ.
- **`(idx a i)`** in a specification is 0 if `i` is out of bounds, and `(row T a i)` is a `T` in which every integer is 0 and every `sum` a left value. The compiler doesn't let a contract depend on that. It
  adds the condition that every index is inside to each clause of `ens`, of an invariant and of a `prove`, and for `req` it
  puts a `prove` with that condition at the start of the body. `trothck` doesn't ask for these: a tree without them means
  what it says.

Faults and the order of evaluation are those of [LANGUAGE_SPEC.md](../../LANGUAGE_SPEC.md#evaluation).

## Lowering

Every type must contain the default value of its kind, 0 or the empty array, also the types of parameters, because the body
works on copies of them. `(int 5 10)` is refused. So is `(rows T)` if an integer in `T` can't be 0, because of the enums in it, see below.

`Prog.lower` in `formal/Troth/Lower.lean` gives a core program, or nothing if the tree is ill-typed or not supported.
Every integer and array inside a value becomes a core variable. A sum becomes a tag, 0 for a left value and 1 for a right
one, and then both sides, of which the one that isn't there holds zeros and empty arrays. A function's core variables
are, in order: its parameters, which keep their values; its results, first the parts of its value and then the final
values of its `&mut` parameters; all source variables, of which the parameters start as copies; and temporaries.

A call with elements copies each to a temporary, which is the `bounds` check, then has an `assert` for every two of the same array, the core
call with the temporaries, and a store for each element. For an array of structs, that is one temporary and one store for each column of the part, so what the
call doesn't get stays as it is, also if two parts of the same element are arguments. Its arguments by value are put in temporaries first, so that their
faults come before those.

An array of structs becomes one core array for each integer in a struct, its columns, with the range of that integer. An enum in an element has a column for
each tag and those of all variants, in which the variants that an element isn't have zeros. So equal elements have equal integers in all columns. A read of an element reads
the same index of each column that is needed, a store stores to each column of the part, and a fill fills each. A literal is a fill with the first element
and then stores of the others. Two of these arrays are equal if all columns are. `perm` of two of them is `perm` of the two lists of columns, which core compares row by row.

The columns of one array are always equally long, but core doesn't know that. So the lowering adds this claim, `len` of each
column equals `len` of the first, to `req` for the parameters, to `ens` for the results, to the invariant of a loop for the arrays that the loop
changes, and as a `prove` after an `if` or `case` for those that it changes or gives as its value. Variables that are first assigned inside of the loop, `if` or `case` are left out
(`Exp.sets`), since core knows nothing about them on the other way. All but those in `req` have to be proved for each program. That those in `req`
are true whenever the arguments have their types is part of the proof of the lowering (`Fn.pre_core`).

An expression that core has too is lowered as it is. Any other becomes statements that put its value in temporaries.
A loop's condition can't need statements. An `if` or `case` inside a term of a specification is moved out of the formula
around it, which is repeated for each case, without those that take the same condition as true and as false. Two sums are equal if their tags are, and what is inside the side that is
there.

`trothck` also type checks the core program, and that is the only check of ranges. A tree that the compiler printed
always passes; if it doesn't, that is a bug, and `troth prove` fails with "not verified".
