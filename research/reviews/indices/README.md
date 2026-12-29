# Review of the check that indices in contracts are inside of their arrays

I am an AI reviewer. I didn't write the change, but this doesn't replace a review by a person.

Reviewed: commit 9fbff58 (`index-check`) against b57a96c (`next`): `tree.rs`, `interp.rs`, `report.rs`, `gen.rs`, `tests/proofs.rs`.

**Result: I found no contract that is accepted although it can need an index outside of an array, no wrong binder, and no
difference between the interpreter and the tree. I found five smaller problems: two about contracts that no longer
verify because of their size, and three about messages and documents.**

## Findings, the most severe first

### 1. A repeated index makes `trothck` run out of memory (medium)

Every use of an index adds its own condition, also when it is the same one again. After spec functions are expanded there can be
thousands, and the obligations grow with the square of their number, since each one lists the ones before it.

```troth
spec fn s0(a: [u8], i: u64) -> u64 { a[i] }
spec fn s1(a: [u8], i: u64) -> u64 { s0(a, i) + s0(a, i) }
// .. and so on, up to
spec fn s12(a: [u8], i: u64) -> u64 { s11(a, i) + s11(a, i) }
fn f(a: [u8], i: u64) requires { i < a.len() } ensures { s12(a, i) >= 0 } { }
```

`next` verifies this in 0.2 s. Now `troth prove` gives no answer: it stops at 1.5 GB (`TROTH_MEMORY_MB=1500`), and without that a
run was stopped at 4 GB in all. One function less takes 6 s instead of 0.1 s. The limits for `spec-too-large` don't catch
it. `next` has the same growth if a contract has that many `&&`, but there the author wrote them.

Fix: in `both`, return `p` if `p == q`. I tried this in a copy: all sizes up to 14 functions take as long as on `next`, and
`oracle.py run 0 300` finds no disagreement. It doesn't help if the indices differ.

### 2. Contracts that compiled are now `spec-too-large` (low)

- Quadratic growth of `&&` and `||`: the condition of the k-th part repeats all parts before it. 120 calls of a spec function with 27
  parts, joined by `&&`, verify in 0.1 s on `next` and are refused now. 60 of them take 2.1 s instead of 0.1 s, with a tree of 2.7 MB
  instead of 87 kB. As separate clauses they are fine.
- Depth: `a ==> b ==> ..` and `else if` need two levels for each one. Five spec functions, four of them with 185 `==>` that call the
  one before (`a[0] >= 0 ==> a[1] >= 0 ==> .. ==> s3(a)`), verify on `next` and are refused now.
- Without any index: `visited` counts every expression at least twice now. 17 functions as in finding 1 with `i` instead of
  `a[i]` verify on `next` in 2 s and are refused now.

In random programs this was rare, about 1 in 600. Growth is never exponential where `next` isn't. Fix: for a chain of
`&&`, `I1 && (c1 ==> (I2 && (c2 ==> ..)))` has linear size. Don't count `visited` in `inside` for expressions without an index, or
find out once per spec function whether it has one. Otherwise, say in LANGUAGE_SPEC.md that these conditions count.

### 3. The note about an index appears where there is none, and is missing where there is one (low)

`is_index` takes every goal `0 <= x` and `x < a.len()` for an index. These have no index, and get "this can come from an index in the
contract, which must not be out of bounds":

```troth
fn f(x: i64) -> i64 ensures { result >= 0 } { x }
fn lt(a: [u8], i: u64) ensures { i < a.len() } { }
```

It is missing here, because `is_index` doesn't know `||`:

```troth
fn g(a: [u8], i: u64) ensures { i < a.len() || a[i] == 0 } { }
```

Fix: look for an index in the clause itself, also in the spec functions it calls, and handle `Form::Or`.

Related: in `--json`, the condition for `requires` still has the kind `prove`, while the text says `bounds`. `troth run` says
"`ensures` doesn't hold for this result" if only an index is outside (`fn h(a: [u8]) ensures { a[0] == 0 } { }` with `[]`), and says
nothing about an index in `requires`.

### 4. `troth run` no longer notices some false `ensures` (low)

Quantifiers in `interp.rs` go on after their value is certain. With `fn f(n: u64) ensures { forall i in 0..n: i < 5 } { }`,
`troth run FILE f 9000000000` says on `next` that `ensures` doesn't hold. Now it takes 0.9 s, runs out of steps, and says nothing.
Fix: a false `forall` or a used-up budget can report what is known, or `troth run` can say that it couldn't check `ensures`.

### 5. Positions and documents (low)

- `troth mutate` reports "return zeros at once" at the first clause of `requires` that has an index, instead of in the body, because
  `first_label` finds the ghost `prove`. Reproduction: `fn f(a: [u8], i: u64) -> u8 requires { i < a.len(), a[i] > 3 } ensures { result >= 0 } { let x = a[i]; x }`.
- LANGUAGE_SPEC.md still says about `a[i]` out of bounds "It isn't an error, so guard it", and PROGRESS.md still lists this check as
  something to come. SOURCE.md doesn't mention the ghost `prove` that a tree has for `requires`.

## Method

`oracle.py` generates random clauses and has its own evaluator, written from LANGUAGE_SPEC.md and the claims of the change. The clauses
have spec functions in spec functions, enums with 1, 2, 3 and 5 variants, `_` arms, matches in arguments, quantifiers and values of
matches, arrays in structs, tuples and enums, `&mut` with `old` and `final`, `result`, `==` on whole values, `permutation`, arrays of
booleans, and empty and negative ranges. Names repeat between spec functions, functions and arms.

- `run`: `ens` in `trothck run` has to be exactly "true, and no index outside", so a condition that is lost, too strong or at the
  wrong binder shows. The tree has to be the one of `next` apart from the condition, and `requires`, `invariant` and `prove` have
  to have the same condition. The interpreter has to agree in all four places. Seeds 2000 to 4399: 1,329,356 runs, in 157,477 of which
  the clause was true with an index outside. No disagreement, and no tree that `trothck` calls ill-typed.
- `prove`: seeds 0 to 659 with 150 inputs for each function: 9,184 functions, 2,552 proved, none with an input here that breaks it.
  876 functions that `next` proves have such an input, and all are refused now. No function is proved only now. Five
  functions are proved only by `next` without a counterexample among these inputs. For all five I found one with more and longer inputs.

`planted.py` puts bugs into a copy. The oracle notices 16 of 17, among them wrong binder depth and lost conditions. It misses that
`interp.rs` doesn't reset `outside` before a clause.

`guarded.py` has 26 true and guarded contracts (`i * w + j`, `permutation`, `a[p[i]]`, `/`, `%`, matches, loops, `&mut`). They and all
files in `examples/` verify on both versions. By hand: trees with several clauses in `requires`, with `mut` and `&mut` parameters, recursion
and an early `return` are as they should be. The tests of the repository pass (`cargo test --release`).

`growth.py` measures findings 1 and 2.

```sh
export TROTHCK=formal/.lake/build/bin/trothck TROTH=target/release/troth OLD=TROTH_OF_NEXT INTERP=COPY/target/release/examples/interp
python3 tools/limit.py --seconds 100 4 python3 research/reviews/indices/oracle.py run 2000 3200
INPUTS=150 python3 tools/limit.py --seconds 170 4 python3 research/reviews/indices/oracle.py prove 0 330
python3 tools/limit.py --seconds 590 4 python3 research/reviews/indices/planted.py COPY
python3 tools/limit.py --seconds 300 4 python3 research/reviews/indices/growth.py
```

COPY is a copy of the repository with `interp.rs` of this folder in `crates/troth/examples/`.

## Not checked

- `decreases`, which the change leaves out on purpose. An index outside is still 0 there.
- Whether `Size` is always at least the size of the lowered conditions. I read it and found nothing wrong.
- `gen.rs`, beyond reading it. Clippy and rustfmt. Linux.
- Loops and calls with random contracts: `invariant` was tested on a loop that doesn't run.
- Values outside of `i128` in the interpreter.
