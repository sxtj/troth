# The Troth language, version 0.1

Status: normative for the surface syntax. Everything here is implemented unless it is under "Not in 0.1". What a
program means is defined in Lean, on its typed tree ([SOURCE.md](docs/specification/SOURCE.md)).

## Example

```troth
spec fn sorted(a: [i64]) -> bool {
    forall i in 0..a.len(): forall j in i..a.len(): a[i] <= a[j]
}

/// Index of `target`, or `a.len()` if it isn't there.
fn find(a: [i64], target: i64) -> u64
    requires { sorted(a) }
    ensures {
        result <= a.len(),
        result < a.len() ==> a[result] == target,
        result == a.len() ==> forall k in 0..a.len(): a[k] != target,
    }
{
    let mut lo: u64 = 0;
    let mut hi: u64 = a.len();
    while lo < hi
        invariant {
            lo <= hi, hi <= a.len(),
            forall k in 0..lo: a[k] < target,
            forall k in hi..a.len(): a[k] > target,
        }
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2;
        if a[mid] == target { return mid; }
        if a[mid] < target { lo = mid + 1; } else { hi = mid; }
    }
    a.len()
}
```

## Lexical structure

Identifiers are `[A-Za-z_][A-Za-z0-9_]*`. Integers are decimal, or hexadecimal with `0x`, and at most 2^127 - 1. After
the first digit or `0x`, a `_` may stand anywhere and means nothing. A byte literal, such as `b'a'`, is another way to write an integer,
here 97. Between the quotes stands one character from a space to `~`, except `'` and `\`, or one of `\n`, `\t`, `\r`, `\0`, `\\` and `\'`. `//` starts a comment that ends with the line. White space is
spaces, tabs and ends of lines. Others, such as a no-break space, are errors outside of comments.

A line ends with a line feed, or with a carriage return and a line feed. Tabs are allowed. Other control characters,
other line and paragraph separators, and marks that change the direction of text are errors, even in comments,
because an editor could show such a program differently from what the compiler reads.

Keywords: `const fn spec struct enum let mut if else match while return assert prove true false as requires ensures
invariant decreases forall exists in result old final permutation _`. They can't be identifiers.

## Grammar

```
file      ::= item*
item      ::= fn | specfn | struct | enum | const
const     ::= "const" NAME ":" type "=" ("-"? INTEGER | "true" | "false") ";"
struct    ::= "struct" NAME "{" (NAME ":" type),* "}"
enum      ::= "enum" NAME "{" (NAME ("(" type,* ")")?),* "}"
fn        ::= "fn" NAME "(" param,* ")" ("->" type)? ("requires" clauses)? ("ensures" clauses)?
              ("decreases" spec)? block
param     ::= "mut"? NAME ":" type | NAME ":" "&" "mut" type
specfn    ::= "spec" "fn" NAME "(" (NAME ":" type),* ")" "->" type "{" spec "}"
clauses   ::= "{" spec,* "}"
type      ::= "bool" | "i8" | "i16" | "i32" | "i64" | "u8" | "u16" | "u32" | "u64"
            | "[" type "]" | NAME | "(" type,* ")"
block     ::= "{" stmt* expr? "}"
stmt      ::= "let" "mut"? NAME (":" type)? "=" expr ";"
            | "let" "(" ("mut"? NAME),* ")" "=" expr ";"
            | place "=" expr ";" | expr ";"
            | "if" expr block ("else" (block | if))? | match
            | "while" expr ("invariant" clauses)? ("decreases" spec)? block
            | "return" expr? ";" | "assert" expr ";" | "prove" spec ";"
place     ::= NAME ("." NAME)* ("[" expr "]" ("." NAME)*)?
match     ::= "match" expr "{" arm* "}"
arm       ::= pattern "=>" (block ","? | expr ",")
pattern   ::= "_" | NAME "::" NAME ("(" ("_" | "mut"? NAME),* ")")?
```

`X,*` is a list separated by commas, which may end with one. The last arm of a `match` needs no comma. The parentheses
of a variant can't be empty. A place, or its beginning, may stand in parentheses, as in `(s.a)[0] = 1;`.

A statement, or the end of a block, that starts with `if` or `match` is only that `if` or `match`: `if c { 1 } else { 2 } - 1` is a statement and then `-1`. With
parentheses around it, it can be a part of an expression. If it comes last in a block, without a `;`, it is the value of the block.

Of several errors in the text, the compiler reports one: the first character that no program may contain, or else the first malformed or
unknown token, or else the first place where the grammar doesn't go on. Errors in types and names come after these.

Expressions, loosest first: `||`; `&&`; `== != < <= > >=` (not associative); `+ -`; `* / %`; `as type`;
unary `- !`; postfix `.field`, `.0`, `[i]`, `.len()`, `f(..)`. Primaries: literals, names, `( .. )`, tuples
`(a, b)`, struct literals `Name { field: e, .. }`, variants `Name::Variant(a, b)` and `Name::Variant`, arrays `[a, b, c]`
and `[element; length]`, `if c { .. } else { .. }` and `match`. An argument of a call is an expression, or `&mut` and a
place. A struct literal can't appear directly in the condition
of an `if` or `while`, in the value of a `match`, or in a measure. Inside of parentheses, brackets or braces there, it can.

A tuple has at least two components, in types, values and patterns: `(T)` is `T`, and `(e)` is `e`. `()` is a type
but not an expression. `[]` is an error; an empty array is `[0; 0]`.

Specifications use the same expression syntax, plus, looser than `||`: `==>` (right associative) and the
quantifiers `forall k in lo..hi: P` and `exists k in lo..hi: P`, whose body extends as far as possible. `lo` and `hi` can't contain
`==>` or a quantifier without parentheses around it. Two more
primaries are `old(NAME)`, `final(NAME)` and `permutation(a, b)`. Lists of expressions may end with a comma too, also the one of `permutation`.

## Types and values

- Integers have a fixed width. There is no implicit conversion, and a literal takes the type its context
  gives it. Without one, it is `i64`. A literal that doesn't fit is a compile-time error.
- `e as T` converts between integer types and **faults if the value doesn't fit**. It never truncates.
- `[T]` is an array with a length that is fixed when it is created and is at most
  2^63 - 1, so `(lo + hi) / 2` can't overflow for two `u64` indices. Arrays, structs, enums and tuples
  are values: assigning or passing one copies it. `&mut` parameters are the only way to change a variable of
  the caller.
- The elements of an array are integers, booleans, or structs, tuples and enums of these, also inside of each other, but without an array in them. An element that is a struct or
  tuple needs at least one integer, boolean or enum with several variants in it. Anything else is the error `array-element`.
- The elements of a new array have the type that the context gives them. Without one, they have the type of the first element without an integer literal that takes its type from the context, or of the
  first element if there is none. So `[1, x]` has the type of `x`, and `[(1, 2), (3, x)]` is an error if `x` isn't an `i64`: write `let a: [(i64, u8)] = ..`. The length can have any
  integer type.
- A value of an enum is one of its variants, with values for the fields of that variant. An enum has at least one variant.
- Fields of structs and variants may have any type except `()`. A struct or enum can't contain itself.
- Structs, enums, functions, `spec fn`s and constants share one namespace, and a name is defined once. Their order doesn't matter.
  The names of the built-in types are taken there.
  A variant is always written with the name of its enum.
- A constant is an integer or a boolean, and its value is a literal, or `-` and a literal. Its name means that value, of its type, in
  code and in specifications. No variable can have the name of a constant.
- The parameters of `main` come from the command line, so they are integers, booleans or arrays of these, and not `&mut`.

## Mutable parameters

```troth
fn deposit(balance: &mut i64, amount: i64)
    requires { 0 <= amount, balance + amount <= 1_000_000 }
    ensures { final(balance) == old(balance) + amount }
{ balance = balance + amount; }
```

A function can change its `&mut` parameters, and the caller sees that: after `deposit(&mut account.balance, 5);`, the field
has its new value. In the function, `balance` is a variable like any other, without a `*`.

- **Meaning: copy in, copy out.** A call evaluates the arguments by value and the indices in `&mut` places from left to right,
  then copies the `&mut` places in, runs the function, and copies the final values back when it returns, also after an early `return`. So in
  `f(&mut x, g(&mut x))`, `f` sees what `g` did.
- `&mut` isn't a type. It can only stand before the type of a parameter of a `fn` and before the argument for it
  (`mut-position`). It can't be stored or returned, so there are no lifetimes.
- The argument is a variable that can be assigned, a field of one, an element of an array there, or a field of that element: `&mut x`, `&mut s.a.b`,
  `&mut s.a[i]` or `&mut s.a[i].b.c` (`mut-place`). A field of an element needs something in it that can change, like the element itself: an integer, a boolean, or an enum with several variants. Inside of the function, `&mut p` passes a `&mut` parameter `p` on.
- The caller has to write the `&mut` (`mut-missing`).
- The place has exactly the type of the parameter (`mut-type`).
- The `&mut` places of one call don't overlap: none of them is another one or a part of it (`mut-overlap`). `&mut s.a` and
  `&mut s.b` are fine together. An argument by value is a copy, so `f(&mut a, a)` is fine too.
- An array overlaps with each of its elements, whatever the index. Two elements of one array, as in
  `swap(&mut a[i], &mut a[j])`, have to be different ones when the call happens. If both indices are the same literal, that is a
  compile-time error. Otherwise it is checked when the program runs, and `troth prove` has to prove it. The same goes for an element and a field of one, as in
  `f(&mut a[i], &mut a[j].x)`. Different fields, as in `swap(&mut a[i].x, &mut a[j].y)`, are apart, also if `i == j`.
- After all arguments are evaluated, and before the function starts, the call faults with `bounds` if one of these elements doesn't
  exist, and then with `assert` if two are the same.
- A function may replace a whole array, and so change its length.

## Evaluation

- Strict, left to right. `a[i] = e` evaluates `i`, then `e`, then checks the bounds. `&&` and `||` stop early.
- `+ - *`, unary `-`, `/`, `%` and `as` fault if the result doesn't fit the type. `/` and `%` truncate
  toward zero and fault on zero, and also when the quotient doesn't fit, as in `i64` `MIN % -1`. So unary `-`
  on an unsigned type faults for every value except 0.
- `[a, b, c]` evaluates its elements from left to right. `[e; n]` evaluates `e`, then `n`, each once, even if `n`
  is 0. It faults with `overflow` if `n` is negative or above 2^63 - 1.
- `a[i]` faults if `i` is out of bounds. The index can have any integer type.
- `a[i].x = e` changes one field of a struct in an array, and `a[i].x.y = e` a field of that. It evaluates `i`, then `e`, then checks the bounds, like `a[i] = e`, and the other
  fields stay. If the field has no integer, boolean or enum with several variants in it, it is an error (`array-element`).
- A fault ends the program. It can't be caught. The faults are `overflow`, `div-zero`, `bounds` and `assert`.
- `match e { .. }` evaluates `e` once, and then only the arm for its variant, whose variables are copies of the fields.
  Every variant needs an arm, and only one. `_` stands for all variants that have none, so it comes last, and it is an
  error if there are none left. Patterns can't be nested, and there are no literals, guards or alternatives.
- The arms of a `match` have one type, like the blocks of an `if`. As a statement without `;` it has no value. An `if` without `else` has the type `()`.
- A function without a result type returns `()`. Otherwise every path must return a value, or it is a
  compile-time error. Every loop counts as one that can end, even `while true`.
- Running out of memory or stack is outside the semantics, and no theorem speaks about it.

## Specifications

- Integers in specifications are mathematical integers, so `a + b` can't overflow there, and values of different
  integer types can be mixed. A `spec fn` with an integer parameter takes any integer, whatever its width. The types
  of arrays still have to be the same: `[u8]` isn't `[i64]`. `as` isn't allowed. `/` and `%` need a literal divisor
  above zero, and truncate toward zero as in code.
- A specification can't contain statements or create arrays, and its `if` always has an `else`. `match` works as in code.
- In a specification, `a[i]` out of bounds is 0, or a struct in which everything is 0 or `false` and every enum the first variant, but no contract can be proved that depends on it. In `ensures`, `invariant`
  and `prove`, a clause with such an index counts as false. In `requires`, the function has to prove that there is none, for
  which it may use everything that its `requires` says. `&&`, `||`, `==>`, `if` and `match` look only at the parts that
  they need, from left to right, so `i < a.len() && a[i] == 0` is fine. A quantifier looks at every value of its variable:
  `exists k in 0..9: a[k] == 0` needs nine elements. Measures are left out: there, such an index is just 0.
- `==` and `!=` on arrays, structs, enums and tuples compare the contents, only in specifications.
- `permutation(a, b)` says that two arrays of the same type have the same elements, each equally often, in any order. For structs, tuples and enums, these are whole elements: `(1, 1), (2, 2)` is no
  permutation of `(1, 2), (2, 1)`.
- `requires` can mention parameters. `ensures` can also mention `result`. A parameter there means its
  **value on entry**. For a `mut` parameter this must be written `old(p)`; a bare `p` is an error, so that
  the clause can't be misread. `requires` always means values on entry, so it uses the bare `p`, and `old` isn't
  allowed there. `old` takes only `mut` and `&mut` parameters.
- `invariant` and `prove` mention every variable in scope with its current value. `old(p)` is the value of
  a `mut` or `&mut` parameter on entry.
- For a `&mut` parameter, `ensures` has two values: `old(p)` on entry, and `final(p)` when the function returns. A bare `p`
  is an error (`bare-final`). `final` is allowed only in `ensures` and takes only `&mut` parameters.
- Code after a statement that always returns is an error (`unreachable-code`), because nothing in it would be checked.
- `assert e` is executable and is checked at run time. `prove P` is ghost: it never runs.
- A `spec fn` is a non-recursive definition that is expanded where it is used. It exists only in
  specifications. Executable functions can't be called in specifications, and the other way around.
- A name bound by a quantifier, or by a pattern in a specification, can't shadow another name, including those of
  structs, enums and functions. In code, a `let` or a pattern may shadow a variable, except that a function with
  `ensures` can't shadow a parameter.
- A variable in a pattern can't have the name of a variant of any enum, because it would look like that variant but take
  every value.

## What verification establishes

`troth prove` succeeds if the Lean checker accepts a certificate for every obligation. Then, for every
input that satisfies `requires` and has the right types, the program doesn't fault, and if it returns, `ensures`
holds. Every contract that a run comes to on the way is true too: each `prove`, each invariant whenever the loop's
condition is evaluated, and `requires` and `ensures` of the functions that it calls. This is **partial correctness**: the
program may also run forever, and then what comes after says nothing.

A function is **total** if every loop in it has a `decreases` clause and it only calls total functions, where
functions that call each other in a cycle (or themselves) each need a `decreases` clause too. The compiler works
this out, and `prove` reports `total` or `partial` for each function. For a total function, verification
also shows that it returns after finitely many steps. A measure is an integer: it must be at least 0 at
the start of an iteration, or when a recursive call is made, and must be smaller at the end of the iteration, or for
the arguments of the call. A function's measure can mention only its parameters, with `old(p)` for a `mut` or
`&mut` one. It is evaluated only when a call in the function may lead back to it, so on a function without recursion
it says nothing. A measure can't contain `if`, or a `match` with more than one arm.

A `decreases` on a function that isn't total is an error (`unchecked-measure`), since nothing would check it.

Running out of memory or stack isn't covered by either. The statement is about the
typed tree of the program; see [SOUNDNESS.md](SOUNDNESS.md) for what is trusted.

## Rejected in 0.1, with an error

Calls in a loop condition or on the right of `&&` or `||`, also inside a block there; arrays of arrays, or of
structs, tuples and enums that contain one; assigning to a component of a tuple (`t.0 = e`, `a[i].0 = e`); recursion through structs and enums; reading an uninitialized
variable (every `let` has an initializer).

A loop condition can't contain an `if`, a `match` or a new array. It can't use `==` or `!=` on the result of `!`, `&&`, `||` or a
comparison, or take a component of a tuple or struct literal whose components aren't all variables or constants. `a[i].x` is fine.
Compute such a condition in the body.

## Limits

The compiler rejects a program, with an error, if

- its syntax tree is more than 200 levels high. These are each a level in what is around them: a type, an expression, a block, an `if`, a
  `match`, and the operand of `-`, `!` or `&mut`. Every operator of a chain such as `a + b + c` is a level on top of its operands, and so are
  `as`, an index and a field;
- a type has more than 256 parts, counting every struct, enum, variant and tuple, integer and boolean inside it. An array counts as one of its elements;
- the elements of an array literal have more than 200 integers and booleans together, or a `fn` or `spec fn` has more than 200 parameters. An element that is an enum has those of
  all its variants, and one less than it has variants on top;
- a call has more than 32 elements of arrays as `&mut` arguments, since every two of one array are compared;
- its code has more than 1,000,000 expressions and parts of the types that they carry. The body of a `_` arm counts once
  for each group of variants that it takes, since the tree has a copy for each;
- the variables of a function have more than 10,000 parts, with the parameters counted twice, `&mut` ones three
  times, and with those that a `match` needs for a group of variants;
- its specifications have more than 1,000,000 nodes together, or one is more than 1,000 levels high, after
  expanding the `spec fn`s.

`troth run` gives up, and says so, after 100,000,000 steps, at 20,000 nested calls and expressions, or if the
program creates an array with more than 10,000 elements. Creating, copying or comparing an array takes as many
steps as it has elements. These limits aren't part of the semantics, and what `troth prove` establishes doesn't
depend on them.

`troth build` makes a program that has none of these limits, but stops with exit code 3 when it is out of memory or stack.
Its `main` can't have `requires` (`native-requires`). With `--no-copies` it also refuses a program in which an array gets a second owner somewhere, and so may be copied (`array-copied`).

## Programs that read and write

A program with `fn start() -> S` and `fn step(s: S, input: [u8]) -> (S, [u8])`, for any type `S`, can run in a loop. `start` makes the first state. `step`
gets the state and what was read, and returns the next state and what to write. An empty `input` is the end of the input. It comes exactly once, and then the
program ends. How the input is cut into chunks isn't defined. Other types are the error `step-shape`.

`troth serve` evaluates `requires` of `step` before each call and stops if it is false. It refuses a `step` or `start` that may never return (`step-partial`), unless there is
`--partial`. `troth build` makes a native program of `main`, or of `start` and `step` if there is no `main`. It needs a proof that every call satisfies `requires` (`step-requires`).

## Programs in several files

A program can be in several files. Each has the grammar of `file` on its own, and the program has the items of all of them. The order of the files changes neither the meaning nor what verifies, but it can change on which values `troth prove` tries a function. All items share one set of names, as in one file, so a name that two files define is the error `duplicate-name`, and
nothing is hidden from another file. A file can be empty.

On the command line, the first argument is a file, and so is every one after it up to the first that doesn't end in `.troth`. Large and small letters are the same there, and something has to stand before the dot. If the first one starts with `--`, no others follow.

## Files with approved contracts

`troth prove FILE.. --approved APPROVED` reads one more file, which is no part of the program. It has the same grammar, except for functions:

```
fn        ::= "partial"? "fn" NAME "(" param,* ")" ("->" type)? ("requires" clauses)? ("ensures" clauses)? ";"
```

`partial` is a keyword only there, in front of `fn`. The file is checked as a program of its own, so its names mean what it says, whatever the program has under the same names. It needs at least one function (`approved-empty`).

- Each `struct` and `enum` in it must be in the program with the same names, fields, variants, types and order (`approved-type`).
- Each function in it must be in the program (`approved-missing`), with the same types of parameters and result, and `&mut` at the same ones (`approved-type`). It must be total, unless it has `partial` in the approved file (`approved-partial`).
- Whenever the approved `requires` holds, that of the program must hold (`approved-requires`), and then the approved `ensures` must follow from the one of the program (`approved-ensures`). This is an obligation like any other. Only the contract of the
  function in the program is known for it, not its body.

A function without a body is an error in a program.

## Not in 0.1

Ownership, references that can be stored or returned, slices, recursive types, nested patterns,
generics, modules with names of their own, closures, effects, error handling, wrapping and saturating operators, strings, floating point.
