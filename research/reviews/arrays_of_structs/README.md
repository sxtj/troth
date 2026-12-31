# Review of arrays of structs

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. "Observed" means that a command showed it.

Reviewed: branch `rows` before its commits were put together, against `35ef3d2`. The author has shortened this report and added the lines that start with "Since then".

**Result: I found no false contract that verifies, and no difference between the ways to run a program. But a new array of structs in a branch, an arm or a loop made a function unprovable.**

## Findings, the most severe first

### 1. A new array of structs in a branch, an arm or a loop can't be verified (observed)

```troth
struct P { x: i64, y: i64 }
enum E { A([P]), B }
fn f(e: E) -> u64 { match e { E::A(ps) => ps.len(), E::B => 0 } }
```

ends with `array-lengths`, and so do `if c { let b = [P { x: 1, y: 2 }; 3]; }`, a copy of a parameter in a branch, a local struct with an array of structs in it, and `E::A(_) => 1`. In a loop, the invariant of the user is blamed. It works with `[i64]`, with a
struct of one field, and if the variable is declared before the branch. No false claim is accepted because of this.

Cause: `Ctx.evensOf` claims equal lengths for every variable that the statement assigns, also for those that exist only in one branch. On the other way, nothing is known about them. The guide, KNOWN_LIMITATIONS.md, decision 17 and the message said that this happens only after very many branches.

Since then: fixed. Claims are only about variables that exist outside of the branch or the loop (`Exp.sets`). All programs of this finding verify, and are in `tests/proofs.rs::arrays_of_structs_in_branches`. That test, and `claims.py`, would have found it: of 1,027 claims that are true, 192
weren't proved before. Now it is 30 of 501, with other programs, and none of them because of a length.

### 2. The documented limit of branches depends on their shape (observed)

With four fields and a store in each branch: 320 `if`s after each other verify in 3.1 s; one chain of 80 `else if`s in 13 s and 1.5 GB, and 100 don't; 24 chains of five verify in 3.9 s, and 32 don't. Four plain arrays fail at about the same sizes, with less time and memory.

Since then: KNOWN_LIMITATIONS.md has these numbers. They are the same after the fix of finding 1.

### 3. `spec-too-large` for a small contract (observed)

With `spec fn next(a: [O], o: O) -> O { a[o.key] }` and ten fields, six nested calls were refused, although core is small. The estimate forgot that `o.key` is one of ten equal parts once `o` had gone through a parameter.

Since then: fixed, with a test in `tests/hostile.rs`.

### 4. The size limit didn't count types (observed)

The tree has the type of the element at each read. With 250 fields, 3.5 KB of source gave a tree of 217 MB, and `trothck` was stopped because of its memory.

Since then: fixed, with a test. Such a program is refused with `spec-too-large`.

### 5. Errors in documents and messages (observed)

The grammar in LANGUAGE_SPEC.md didn't have `a[i].x = e`, its limit of 256 parts counted arrays, `main-params` didn't say that arrays of structs aren't allowed, and two older documents said that arrays of structs don't exist. Since then: corrected.

## What did not break

| What | Amount | Result |
|---|---|---|
| `compare.py`: values, final values, faults, `requires` and `ensures` of random programs, by my evaluator, `troth run` and `trothck run` | 3,050 programs, about 38,300 calls | no difference |
| `claims.py`: `troth prove` on random claims, where my evaluator knows the truth | 3,700 programs with 2,673 false claims | none verified |
| Native code against my evaluator | 135 programs, 2,152 comparisons | no difference |
| `troth serve` against `troth build`, with arrays of structs in the state | 30 inputs | no difference |
| `trees.py`: trees written by hand, for `trothck` | 63 | none accepted with a wrong meaning |
| Programs at the edge of what is allowed | 67 | an error with a code, or rightly accepted |

`Statements.lean` is the same as before, except for a comment, and the 19 theorems that I looked at depend only on `propext`, `Classical.choice` and `Quot.sound`.

Since then, the author ran the scripts on the fixed version: `compare.py` with 500 other programs, 6,320 calls, and no difference; `claims.py` with 1,800 others, 1,299 false claims, and none verified. **Nobody but the author has read the fixes.**

## What I didn't look at

- The proofs in Lean line by line, and the matching engine with arrays of structs.
- The random programs are small, with arrays of about 3 elements. Mistakes that need long arrays or deep nesting could be missed.

## The scripts

They run from the root of the repository after `cargo build --release`, through `tools/limit.py`, and write to `target/work`. With `PYTHONHASHSEED=0`, the same seeds give the same programs. The numbers above are from runs without it.

| File | What it does |
|---|---|
| `oracle.py` | Random programs, and a second evaluator, written from LANGUAGE_SPEC.md |
| `compare.py FROM TO` | The evaluator against both interpreters, for these seeds |
| `claims.py FROM TO` | Looks for false contracts that verify. With `INCOMPLETE=1`, also for true ones that don't |
| `trees.py` | Trees written by hand. "LOOK" is where I expected something else. All six are fine: a tree is refused, or runs as SOURCE.md says |
| `many.py DIR` | Programs with many branches, for finding 2 |
| `planted.py DIR [NAME..]` | By the author, not a reviewer: 33 mistakes in copies, and what notices each |
