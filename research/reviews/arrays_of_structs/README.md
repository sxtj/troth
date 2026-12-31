# Reviews of arrays of structs

There are two: [step 1](#step-1), and [steps 2 and 3](#steps-2-and-3) with enums in elements, elements as `&mut` arguments, and `permutation`.

## Step 1

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. "Observed" means that a command showed it.

Reviewed: branch `rows` before its commits were put together, against `35ef3d2`. The author has shortened this report and added the lines that start with "Since then".

**Result: I found no false contract that verifies, and no difference between the ways to run a program. But a new array of structs in a branch, an arm or a loop made a function unprovable.**

### Findings, the most severe first

#### 1. A new array of structs in a branch, an arm or a loop can't be verified (observed)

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

#### 2. The documented limit of branches depends on their shape (observed)

With four fields and a store in each branch: 320 `if`s after each other verify in 3.1 s; one chain of 80 `else if`s in 13 s and 1.5 GB, and 100 don't; 24 chains of five verify in 3.9 s, and 32 don't. Four plain arrays fail at about the same sizes, with less time and memory.

Since then: KNOWN_LIMITATIONS.md has these numbers. They are the same after the fix of finding 1.

#### 3. `spec-too-large` for a small contract (observed)

With `spec fn next(a: [O], o: O) -> O { a[o.key] }` and ten fields, six nested calls were refused, although core is small. The estimate forgot that `o.key` is one of ten equal parts once `o` had gone through a parameter.

Since then: fixed, with a test in `tests/hostile.rs`.

#### 4. The size limit didn't count types (observed)

The tree has the type of the element at each read. With 250 fields, 3.5 KB of source gave a tree of 217 MB, and `trothck` was stopped because of its memory.

Since then: fixed, with a test. Such a program is refused with `spec-too-large`.

#### 5. Errors in documents and messages (observed)

The grammar in LANGUAGE_SPEC.md didn't have `a[i].x = e`, its limit of 256 parts counted arrays, `main-params` didn't say that arrays of structs aren't allowed, and two older documents said that arrays of structs don't exist. Since then: corrected.

### What did not break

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

### What I didn't look at

- The proofs in Lean line by line, and the matching engine with arrays of structs.
- The random programs are small, with arrays of about 3 elements. Mistakes that need long arrays or deep nesting could be missed.

## Steps 2 and 3

I am an AI reviewer (Claude), another one than for step 1. I wrote none of the change, but this doesn't replace a review by a person. I observed all findings with commands.

Reviewed: a commit of branch `rows-2` before its commits were put together. The author has shortened this report and added the lines that start with "Since then".

**Result: I found no false contract that verifies, no difference between the ways to run a program, and no crash. The main gap: a swap of two elements through a call isn't proved to be a permutation for elements with most enums or with many fields.**

### Findings, the most severe first

#### 1. `permutation` isn't found after a swap through a call

```troth
enum E { A(i64), B }
fn swap(p: &mut E, q: &mut E) ensures { final(p) == old(q), final(q) == old(p) } { let t = p; p = q; q = t; }
fn f(a: &mut [E], i: u64, j: u64) requires { i < a.len(), j < a.len(), i != j }
  ensures { permutation(final(a), old(a)) } { swap(&mut a[i], &mut a[j]); }
```

This is true, and refused. The search doesn't know that the columns of the other variants are 0. For the same reason, `a == old(a)` isn't found after `a[i] = x`, where `a[i] == x` before. It works for structs of integers with up to 14 fields; with 15 the search gives up. The same swap written in place works with enums, and with 250 fields.

Since then: not fixed. KNOWN_LIMITATIONS.md, the guide and [decision 18](../../../docs/decisions/0018-core-compares-tables.md) say so.

#### 2. The specification and the type checker disagreed on literals

LANGUAGE_SPEC.md took the type of "the first element that doesn't only consist of integer literals". But `[(1, 2), (3, x)]` with `x: u8` is refused, and `[(1, true), (x, false)]` is accepted. Since then: the text says what the type checker does.

#### 3. Wrong sentences

SOURCE.md and LANGUAGE_SPEC.md asked for an integer in every element and part, where an enum with several variants is enough. LANGUAGE_SPEC.md still listed arrays of enums as rejected. KNOWN_LIMITATIONS.md said too little about which enums make a proof fail. Since then: corrected.

#### 4. Another error code than the one in the documents

With very many branches and an array of enums, a claim about the lengths of its columns failed with `prove`, and a goal such as `a.len() == a[] is A or B.len()`, instead of `array-lengths`. Since then: fixed, with tests, also for other messages about such arrays.

#### 5. Limits count elements, not columns

One call with 32 elements of 50 fields each stopped `trothck run` after 60 s. Five calls with two elements of 250 fields need more than 2.5 GB. In ten calls with two of 56 fields, 442 of 2,306 obligations aren't proved. A copy to a variable and back costs about the same. Since then: not changed, but in KNOWN_LIMITATIONS.md.

### What did not break

| What | Amount | Result |
|---|---|---|
| `compare.py`: my evaluator against both interpreters | 3,541 programs, about 44,600 calls. 17,953 of them with enums in elements, 2,618 with parts as `&mut` arguments, 7,536 with `permutation` | no difference |
| `claims.py`: `troth prove` on random claims | 1,908 false ones, 485 of them with a true `permutation` | none verified |
| The same, true claims | 590 | 50 not proved. I read 9: loops without invariants, weak contracts, or finding 1 |
| `permutation` after random swaps of elements and fields | 100 false claims, 600 true ones | no false one verified, 514 true ones proved |
| Programs with `permutation`, and other contracts, by hand | 360 and 39 | no false one verified |
| `trees.py`: trees written by hand | 134 | all as expected |
| Certificates for tables, written by hand | about 21 | the wrong ones rejected, the right ones accepted |
| Native code against my evaluator, for runs without a fault | 120 programs, 676 values | no difference |
| A service with enums in its state: `serve`, `build` and a version in Python | 60 inputs | no difference |

The main theorems, `Cert.check_sound` among them, depend only on `propext`, `Classical.choice` and `Quot.sound`. Reading the four rules for `perm`, their copy in Rust, `Source.lean`, `Lower.lean` and `Statements.lean` showed no mistake.

Since then, the author ran the scripts on the fixed version: `compare.py` with 795 other programs, about 10,000 runs, and no difference; `claims.py` with 1,200 others, 904 false claims, none verified, and 27 of 295 true ones not proved. The 134 trees by hand are as expected. **Nobody but the author has read the fixes.**

### What I didn't look at

- The proofs in Lean line by line, `audit.sh`, and a build of the proofs from nothing.
- Many random changes of certificates. The false claims mostly test the front end and the search. For the checker itself, there are the certificates by hand, the theorems, and reading.
- Faults in native code, `--json`, and the numbers of benchmarks.

## The scripts

They run from the root of the repository after `cargo build --release`, through `tools/limit.py`, and write to `target/work`. With `PYTHONHASHSEED=0`, the same seeds give the same programs. The numbers of step 1 are from runs without it. The second reviewer extended the scripts for steps 2 and 3.

| File | What it does |
|---|---|
| `oracle.py` | Random programs, and a second evaluator, written from LANGUAGE_SPEC.md |
| `compare.py FROM TO` | The evaluator against both interpreters, for these seeds |
| `claims.py FROM TO` | Looks for false contracts that verify. With `INCOMPLETE=1`, also for true ones that don't |
| `trees.py` | Trees written by hand. "LOOK" is where the reviewer expected something else |
| `many.py DIR` | Programs with many branches, for finding 2 |
| `planted.py DIR [NAME..]` | By the author, not a reviewer: 60 mistakes in copies, and what notices each |
