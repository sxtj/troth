# Troth Core: programs, obligations and certificates

Status: normative for the text format. The meaning is defined by `formal/Troth/Syntax.lean` and
`formal/Troth/Semantics.lean`; if this page disagrees with them, they win.

## Who does what

```
source.troth --(Rust: parse, type check)--> source tree                  SOURCE.md
source tree  --(trothck vcgen: lower, then walk)--> obligations
obligations  --(Rust: untrusted search)--> certificates
source tree + certificates --(trothck check)--> verdict per obligation
```

No verdict depends on the text of a core program. `troth core FILE` prints it for people, and `troth build` makes native code from it
([decision 15](../decisions/0015-native-code-through-rust.md)). `trothck check` lowers the tree itself
and computes the obligations again. It never reads obligations from the Rust side, so a wrong or forged obligation
can't lead to a wrong verdict.

## Text format

S-expressions. Atoms are separated by white space or parentheses; there are no strings and no
comments. `N` is a natural number, `I` an integer that may start with `-`. Both are decimal digits only.

```
ty    ::= (int I I) | (arr I I)                       inclusive range of the integer or elements
aexp  ::= I | (var N) | (OP I I aexp aexp) | (cast I I aexp) | (len aexp) | (idx aexp aexp)
OP    ::= add | sub | mul | div | mod                 the two I are the inclusive result range
bexp  ::= true | false | (var N) | (CMP aexp aexp) | (not bexp) | (and bexp bexp) | (or bexp bexp)
CMP   ::= le | lt | eq
term  ::= I | (var N) | (bvar N) | (OP term term) | (len term) | (sel term term) | (upd term term term)
form  ::= true | false | (CMP term term) | (aeq term term) | (perm table table)
        | (hasty term ty) | (not form) | (and form form) | (or form form) | (imp form form) | (all term term form)
table ::= term | (cols term*)                       a term is the table with this one column
stmt  ::= (skip) | (assign N N aexp) | (assignb N N bexp) | (store N N aexp aexp) | (fill N N aexp aexp)
        | (seq stmt stmt) | (ite N bexp stmt stmt) | (while N bexp form (dec term)? stmt)
        | (assert N bexp) | (prove N form) | (call N (N*) N (aexp*)) | (ret N (aexp*))
fn    ::= (fn NAME (params (N ty)*) (locals (N ty)*) (rets (N ty)*) (req form) (ens form) (dec N term)? stmt)
prog  ::= (program fn*)
```

The first `N` of a statement is its label, the number of the `at` around it in the source tree. In `assign`,
`assignb`, `store` and `fill` the second `N` is the variable. `(store l a i e)` sets element `i` of `a` to `e`.
`(fill l a e n)` makes `a` a new array of `n` elements that are all `e`. In `call`, the lists are the result variables,
the function's position in the program, and the arguments.

- `(dec term)` in a loop is a measure, which every iteration must decrease. `(dec N term)` in a function is
  its rank `N` and its measure, which may mention parameters. It claims that the function always returns.
- A `bool` is a variable of type `(int 0 1)`; as a condition, `(var x)` means `x ≠ 0`.
- `(all lo hi p)` means `∀ k, lo ≤ k < hi → p`. Inside `p`, `k` is `(bvar 0)`, and enclosing
  quantifiers are `(bvar 1)`, and so on. `lo` and `hi` are outside the binder.
- Terms are total: `sel` outside the array is 0, `upd` outside it changes nothing, `(div a 0)` is 0 and
  `(mod a 0)` is `a`. Integers in terms and formulas are unbounded.
- `(aeq a b)`: the arrays have the same length and elements. `(perm A B)`: the rows of one table are a rearrangement of
  the rows of the other. A table is a list of arrays, its columns. The first one says how many rows there are, and row `i` consists of element `i` of each
  column, where 0 stands for what a shorter column doesn't have. An array alone is a table with one column. So `(perm a b)` says that array `b` has the elements of `a` in any order, and
  `(perm (cols a b) (cols c d))` says more than `(perm a c)` and `(perm b d)`: the pairs have to be the same.
- Functions are identified by position. Names are only for messages, and may repeat.
- `div` and `mod` truncate toward zero, in expressions and in terms.

## Static rules (checked by `trothck`)

- Every variable that is used is in `params` or `locals`, once. `rets` don't clash with `params`.
- `(OP lo hi a b)`: `a` and `b` are integers; the result has type `(int lo hi)`.
- An integer expression may be used where a wider integer type is expected (`lo' ≤ lo`, `hi ≤ hi'`).
  An array may only be used at exactly its own type.
- A literal `n` has type `(int n n)`.
- Types of locals contain the default value: 0, or the empty array. A parameter's type may even be empty, and
  then the contract says nothing, as with a `req` that is never true.
- `store` and `fill` need an array variable and an element that fits. The length in `fill` must fit
  `(int 0 9223372036854775807)`. `call` and `ret` must match in number
  and types; the variables that receive results are distinct.
- `req` mentions only parameters. `ens` mentions only parameters and `rets`. Formulas in the body
  mention only `params` and `locals`. Quantifier indices are in scope. Measures follow the same rules:
  a loop's sees the variables, a function's sees the parameters.
- Arrays and integers aren't mixed in formulas: `aeq`, `perm`, `len` and the first argument of `sel` and `upd`
  take arrays, everything else takes integers, and `(hasty t ty)` takes what `ty` is.

## Run-time faults

`overflow` (arithmetic or `cast` out of range), `div-zero`, `bounds`, `assert`, `no-return`, and `stuck`
(ill-typed; a type-checked program never gets there). Operands are evaluated left to right. A `store`
evaluates the index, then the value, then checks bounds. A `fill` evaluates the element, then the length. For `div` and `mod`, zero is checked first,
then the range of the quotient, then the range of the result.

## `trothck`

```
trothck types  TREE              exit 0 if every function can be lowered and type checks; prints the ones that don't
trothck core   TREE              prints the core program
trothck vcgen  TREE              prints obligations, in order. `vcgen --short TREE` leaves out what the one before has
trothck check  TREE CERTS        prints a verdict per obligation; exit 0 only if all hold
trothck run    TREE              reads runs from stdin, prints one result per line
trothck serve  TREE CERTS        checks the program, then runs `start` and `step` on stdin
trothck refute OBLIGATIONS CERTS prints a verdict for obligations that don't come from a program, for tests
```

Exit code 2 means that there is no answer, for example because the tree can't be read, lowered or type checked.

`vcgen` prints one `(ob FN LABEL KIND (form*) form ((N N)*))` per obligation: the hypotheses, the goal, and pairs
`(X V)` that say that program variable `X` now has the value of logical variable `V`. The pairs are only for messages. The
functions are in program order, and each one's obligations are in a fixed order. `KIND` is one of
`overflow`, `div-zero`, `bounds`, `assert`, `prove`, `inv-entry`, `inv-step`, `precondition`,
`postcondition`, `no-return`, `decreases`, `unknown-function`.

With `--short`, the hypotheses start with `same N`: the first `N` are those of the obligation on the line before, where its goal
comes after its hypotheses, and only the others follow. Otherwise the text grows with the square of the number of obligations.

`check` reads `(certs ITEM*)`, with one `ITEM` per obligation, in the order of `vcgen`: a certificate
or the atom `none`. It prints `(verdict FN LABEL KIND ok|missing|rejected)` for each.

A run is `(run FN FUEL (VALUE*))`, where `VALUE` is `I` or `(arr I*)`, one for each core parameter, and `FUEL` is the
number of steps in core. By `source_run`, the source program has the same outcome, and by `Fn.pre_core` and `Fn.post_core` its contract has
the same values. The result is one of

```
(done (VALUE*) (req BOOL) (ens BOOL))
(fault NAME (req BOOL))
(fuel (req BOOL))
(ill-typed)                      the arguments don't have the parameters' types
(limit)                          a `fill` or the quantifiers' ranges have more than 10000 elements (nested ones multiply)
```

`serve` reads chunks: the number of bytes on a line, and then the bytes. An empty chunk (`0` on a line) is the end of the input. It writes what
`step` returns for each chunk. Exit code 0 is the end of the input, 1 a `requires` that was false, and 2 anything else, such as a program
that isn't proved or an input that was cut off. See [decision 16](../decisions/0016-programs-that-run-in-a-loop.md).

## Certificates

A certificate refutes a context, which is a list of formulas numbered from 0. It starts as the
hypotheses followed by `(not goal)`. Rules only append.

| Certificate | Meaning |
|---|---|
| `(lin (N I)*)` | Closes. The sum of the listed formulas times their multipliers is a contradiction (below). |
| `(contra N M)` | Closes. Formula `N` is literally `(not p)`, where formula `M` is `p`. |
| `(expand N c)` | Appends the parts of formula `N` (below). |
| `(cases N c d)` | Formula `N` is a disjunction (below). `c` has the first part appended, `d` the second. |
| `(split form c d)` | `c` has `form` appended, `d` has `(not form)`. |
| `(inst N term c)` | Formula `N` is `(all lo hi p)`, where `p` never uses a bound variable as an array. Appends `(imp (and (le lo term) (lt term hi)) p[term])`. `term` has no `bvar`. |
| `(skolem N c)` | Formula `N` is `(not (all lo hi p))`, with the same condition on `p`. Appends `(le lo y)`, `(lt y hi)` and `(not p[y])`, where `y` is `(var k)` and `k` is the least number above every variable in the context (0 if none). |
| `(elem N term c)` | Formula `N` is `(hasty a (arr lo hi))`. Appends `(imp (and (le 0 term) (lt term (len a))) (and (le lo (sel a term)) (le (sel a term) hi)))`. |
| `(lem lemma c)` | Appends the lemma's statement. |

**Linear combinations.** Each listed formula becomes a constraint on a linear expression `e`:

| Formula | Constraint | | Formula | Constraint |
|---|---|---|---|---|
| `(le a b)` | `b - a ≥ 0` | | `(not (le a b))` | `a - b - 1 ≥ 0` |
| `(lt a b)` | `b - a - 1 ≥ 0` | | `(not (lt a b))` | `a - b ≥ 0` |
| `(eq a b)` | `b - a = 0` | | `false`, `(not true)` | `-1 ≥ 0` |

Other formulas are rejected. A multiplier may be negative only for an equality. The certificate is
accepted if the weighted sum of the expressions has no atoms left and a negative constant.

Terms are linearized like this: literals are constants; `add` and `sub` are followed; `(len (upd a i v))` is
`(len a)`, repeatedly. A `mul` is multiplied out if one side is a constant, or if the numbers of atoms on both sides
have a product of at most 64. A product of atoms is an atom that doesn't depend on the order or the
grouping of its factors. Anything else is an atom as written, and atoms are equal only if they are the same term.

**Parts for `expand`.** Anything not listed has no parts.

| Formula | Appended |
|---|---|
| `(and p q)` | `p`, `q` |
| `(not (or p q))` | `(not p)`, `(not q)` |
| `(not (imp p q))` | `p`, `(not q)` |
| `(not (not p))` | `p` |
| `(hasty t (int lo hi))` | `(le lo t)`, `(le t hi)` |
| `(hasty a (arr lo hi))` | `(le 0 (len a))`, `(le (len a) 9223372036854775807)` |

**Disjunctions for `cases`.**

| Formula | First | Second |
|---|---|---|
| `(or p q)` | `p` | `q` |
| `(imp p q)` | `(not p)` | `q` |
| `(not (and p q))` | `(not p)` | `(not q)` |
| `(not (eq a b))` | `(lt a b)` | `(lt b a)` |

**Lemmas.**

| Lemma | Statement |
|---|---|
| `(selupd a i v j)` | `(and (imp (and (eq i j) (and (le 0 i) (lt i (len a)))) (eq (sel (upd a i v) j) v)) (imp (not (eq i j)) (eq (sel (upd a i v) j) (sel a j))))` |
| `(div a D)`, `D` a literal above 0 | With `q = (div a D)` and `r = (mod a D)`: `(and (eq a (add (mul D q) r)) (and (imp (le 0 a) (and (le 0 r) (lt r D))) (imp (lt a 0) (and (lt (sub 0 D) r) (le r 0)))))` |
| `(congsel a i j)` | `(imp (eq i j) (eq (sel a i) (sel a j)))` |
| `(congarr a b i)` | `(imp (aeq a b) (and (eq (sel a i) (sel b i)) (eq (len a) (len b))))` |
| `(mulmono a b c)` | `(imp (and (le a b) (le 0 c)) (le (mul a c) (mul b c)))` |
| `(mulcong a b c)` | `(imp (eq a b) (eq (mul a c) (mul b c)))` |
| `(aeqrefl a)` | `(aeq a a)` |
| `(divvar a d)` | With `q = (div a d)` and `r = (mod a d)`: `(imp (not (eq d 0)) (and (eq a (add (mul d q) r)) (and (and (imp (le 0 a) (le 0 r)) (imp (le a 0) (le r 0))) (and (imp (lt 0 d) (and (lt (sub 0 d) r) (lt r d))) (imp (lt d 0) (and (lt d r) (lt r (sub 0 d))))))))` |
| `(selout a i)` | `(imp (or (lt i 0) (le (len a) i)) (eq (sel a i) 0))` |
| `(aeqtrans a b c)` | `(imp (and (aeq a b) (aeq c b)) (aeq a c))` |
| `(aeqext a b)`, both without `bvar` | `(imp (and (eq (len a) (len b)) (all 0 (len a) (eq (sel a (bvar 0)) (sel b (bvar 0))))) (aeq a b))` |
| `(permeq A B)`, tables with equally many columns, at least one | `(imp E (perm A B))`, where `E` is `(aeq a b)` for the first columns, and `(and E (aeq a b))` for each after them |
| `(permtrans A B C)`, any tables | `(imp (and (perm A B) (perm C B)) (perm A C))` |
| `(permlen A B)`, with first columns `a` and `b` | `(imp (perm A B) (eq (len a) (len b)))` |
| `(permswap A i j)`, with first column `a` | `(imp E (perm S A))`. `E` is `(and (and (le 0 i) (lt i (len a))) (and (le 0 j) (lt j (len a))))`, and `(and E (and (lt i (len c)) (lt j (len c))))` for each other column `c`. `S` has `(upd (upd c i (sel c j)) j (sel c i))` for every column `c` |
| `(permindex A B p)`, with first columns `a` and `b`, tables with equally many columns, all terms without `bvar` | `(imp (and (eq (len a) (len b)) (and (all 0 (len a) R) (all 0 (len a) (all 0 (bvar 0) (not (eq (sel p (bvar 0)) (sel p (bvar 1)))))))) (perm A B))`. With `i = (sel p (bvar 0))`, `R` is `(and (le 0 i) (lt i (len b)))`, and `(and R (eq (sel c (bvar 0)) (sel d i)))` for each column `c` of `A` and the same one `d` of `B`, the first ones included |

`permindex` says: if row `k` of `A` is row `p[k]` of `B`, and `p` names no row twice, `A` is a permutation of `B`. How long `p` and the columns after the first ones are doesn't matter, because `sel` and a row are both 0 where an array ends.

Where the table says nothing about them, lemma arguments may contain any terms. In `permswap`, every column has to have both rows. A shorter one would lose a value: with the columns `1 2` and `5`, a swap
of rows 0 and 1 would turn `(1, 5), (2, 0)` into `(2, 0), (1, 0)`.

## Obligations for a function

The hypotheses start with `(hasty (var i) ty)` for each parameter, then `req`. The checker walks the
body once, keeping for each program variable a term for its current value, and creates new logical variables
where a value becomes unknown: at a loop for each variable that its body assigns, for the results of a
call, for the value of a condition that is assigned to a variable, and where branches join. Every top-level
conjunct of a contract clause, invariant or `prove` is an obligation of its own, and may use the earlier ones. The length of
an array in code is written as that of the array before the last stores, which don't change it.

**After an `if`** with the condition `c`. The branches are walked from the same state, one with `c` and one with
`(not c)`. If only one of them can reach the end, the walk goes on with its state. If both can, their states are
joined, and the hypotheses are, in this order:

1. those from before the `if`, and that evaluating `c` doesn't fault;
2. `(imp c p)` for each formula `p` that the first branch learned, then `(imp (not c) p)` for each from the second.
   These are the hypotheses that the branch added after its condition, joined in pairs eight times: each time, `(and p q)`
   replaces the first two, the next two, and so on. So up to 256 of them end up in one formula;
3. `(hasty x ty)` with a new logical variable `x`, for each program variable whose terms `a` and `b` at the ends of
   the branches differ, the last declared one first;
4. `(imp c (eq x a))` and `(imp (not c) (eq x b))` for each of these, with `aeq` for an array.

3 and 4 leave out the variables that nothing reads any more: neither what comes after the `if` in the same loop body or
function, nor the loop's invariant and measure.

**Termination** (`decreases`). In a loop with a measure `t`, an iteration must start with `0 ≤ t` and end with a
smaller `t`. If the function has a `dec`, every loop that can be reached must have a measure, and every call must go to a function
with a `dec` that has a lower rank, or the same rank, `0 ≤ m`, and `m' < m`, where `m` is the caller's measure
on entry and `m'` is the callee's for its arguments. Ranks are chosen by the compiler and need no trust.
