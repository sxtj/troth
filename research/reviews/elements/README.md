# Review of elements of arrays as `&mut` arguments

I am an AI reviewer (Claude). I wrote none of the change, but this doesn't replace a review by a person. "Observed" means that a command
showed it. "Inferred" means that I only read it or concluded it.

Reviewed: commit fe32ca5 against a95ecd3. It allows `swap(&mut a[i], &mut a[j])`.

**Result: I found no false claim that is accepted, no wrong result and no wrong fault. I found five small problems: three about messages,
positions and documents, and two about time and memory.**

| File | What it does |
|---|---|
| `pairs.py` | 46 pairs of a true and a nearly true claim, 31 programs that must or must not compile, 47 runs, and 37 trees for `trothck` |
| `oracle.py` | Random programs, run by a second evaluator, `troth run` and `trothck run`, and claims of known truth for `troth prove` |
| `Places.lean` | Whether `Place.check` is exact, and whether an audit notices false contracts about elements |
| `same.py` | Whether programs without such calls have the same tree and core as before |
| `growth.py` | Time and memory of large calls |

## Findings, the most severe first

### 1. 32 elements are fine, several such calls in one function aren't (low, observed)

The limit of 32 is for one call. Every pair is an obligation, and each obligation lists all earlier ones, also those of earlier calls. So
memory grows with the square of the number of calls. Two elements in each call are fine.

| Elements in each call | Calls | Obligations | Time | Memory |
|---|---|---|---|---|
| 32 | 1 | 560 | 0.2 s | 55 MB |
| 32 | 2 | 1,120 | 0.5 s | 170 MB |
| 32 | 4 | 2,240 | 1.9 s | 615 MB |
| 32 | 6 | 3,360 | 4.4 s | 1,343 MB |
| 2 | 200 | 1,000 | 3.3 s | 226 MB |

I stopped there. Decision 14 and LANGUAGE_SPEC.md explain the limit for one call. KNOWN_LIMITATIONS.md says that stores in a row grow with
the square, but not that such calls do. Reproduction: `growth.py 32:1 32:2 32:4 32:6`. Fix: say so there, or count the pairs of a whole
function.

### 2. One element makes a call with many arguments by value slow (low, observed)

With an element, all arguments by value are copied to temporaries. 20 calls with 100 arguments by value and one element take 16.3 s to
prove. With a variable instead of the element, they take 1.1 s. With 10 arguments and 100 calls it is 5.0 s and 0.1 s. Memory stays below
30 MB. `trothck core` and `trothck vcgen` need less than 0.2 s for the first program, so I think that the time goes to the runs on samples
(inferred). The limit of 10,000 variables doesn't count temporaries. Reproduction: `growth.py 100:20t 100:20p 10:100t 10:100p`.

### 3. Messages can't tell two indices apart (low, observed)

```troth
fn swap(x: &mut i64, y: &mut i64) { }
fn g(i: u64) -> u64 { i }
fn f(mut a: [i64], i: u64, j: u64) { if i < 3 && j < 3 && a.len() > 5 { swap(&mut a[g(i)], &mut a[g(j)]); } }
```

`troth prove` says `to prove: index != index`, and twice, at the same position, `to prove: 0 <= index && index < a.len()`. The program has
nothing with the name `index`. This happens if no variable has the value of the index any more. With `a[i]` and `a[j]` the message is
right: `i != j`. Fix: use the text of the index as the name of the hidden variable, so that it says `g(i) != g(j)`.

Related: in `--json`, an obligation of kind `mut-overlap` has an `id` that starts with `assert-`. A run and a counterexample say `fault:
assert` for a program without an `assert`. LANGUAGE_SPEC.md says so, but the message could say that two arguments are the same element.

### 4. A fault inside of an index is reported at the whole call (low, observed)

```troth
fn w(x: &mut i64) { }
fn k(mut a: [i64], i: u8) { w(&mut a[i + 1]); }
```

`troth prove` underlines `w(&mut a[i + 1])` for the overflow of `i + 1`. `troth run FILE k [1] 255` gives the position of `i + 1`. The
tree has `(assign (var 2) (at 1 (add ..)))`, and the lowering takes the position around the `assign`. `Maker::call` in `tree.rs` means to
give the index its own position, but this has no effect for an index that core can compute in one expression. Fix: put the position around
the assignment. I moved it there by hand in the tree, and then core has position 1. Other statements such as `a[i + 1] = 3` have been that
coarse before.

### 5. Documents (low, observed)

- At fe32ca5, PROGRESS.md says 554 obligations and nothing about this change, while HANDOFF.md says 557 and refers to PROGRESS.md for the
  tests. 557 is right. Later commits on `mut-elements` have fixed this.
- `docs/design/MUTABLE_REFERENCES.md`, "Known limitations", still says "until stage 2 no array elements". Stage 2 is built.

## The claims of the change

1. **Order and faults: holds** (observed). In random programs, 32,779 calls with an element were entered and 19,831 ended with a fault
   before that, as LANGUAGE_SPEC.md says. By hand: a value or an index that faults comes before the checks, `bounds` of any array before
   `assert`, an array that gets shorter or longer in a later argument, an index that returns, and final values that go to the old index.
2. **Compile errors: hold** (observed). An array or struct with an element inside of it is refused in both orders, also with other
   arguments between. So are equal literals, also written as `1` and `(1)`, and `-1` twice. `a[1]` and `a[1 as u8]` are left to the proof.
   33 elements are refused, also if they are of 33 arrays.
3. **`trothck` alone: holds** (observed). It lowers none of 31 wrong trees: overlaps in any order, the variable with the index as another
   place, elements of elements, of integers, sums and tuples, wrong ranges, unknown variables, and elements in `assign`, `store` and
   `case`. One index variable for two elements of one array is not an overlap for `apart`. It is lowered with an `assert` that is always
   false, and the run ends there. `Place.check` is also exact on 12,719 lists of one to three places: if it allows them, all of them keep
   their new values in every order, and if it says `stuck` or `assert`, one is lost in some order.
4. **Theorems: hold.** The text of the headline theorems is the same, and Statements.lean only got new examples (observed). No definition
   of core, of its types or of the checker changed. In Source.lean, only `Exp.run` for a call changed, which now asks `Place.check` first,
   and `Place` has a new case (observed). `formal/audit.sh` says ok. The theorems aren't empty for these calls: an audited run is `broken`
   if `ensures` is false for an element, for the callee or for the array of the caller, or if the element leaves its type (observed,
   `Places.lean`).
5. **Older programs: hold** for everything that the compiler prints (observed). 19 files and 900 random programs give the same tree and
   the same core before and after. For the files, `prove --json` is also the same. 875 of the 919 can be lowered to core at all. But the
   new check is for every call, so `trothck` now refuses two kinds of trees without elements that it took before. The compiler prints
   neither: the same place twice without any integer inside, which decision 14 says, and a part of a tuple of places, as in `(fst (pair
   (var 1) (var 0)))`, which it doesn't say. Such calls had a meaning and are `stuck` now. That accepts less and weakens no theorem.
6. **Tools: hold, apart from findings 3 and 4** (observed). The kind `mut-overlap` appears only for these calls, and not for `assert
   f(&mut a[0]);`. Evidence can be checked again with `trothck check`, and is deleted when the program stops verifying. `mutate` works. It
   also stopped making a mutant that removes the hidden assignment of a `match` whose only arm is `_`, which nobody wrote either.

## Numbers of `oracle.py` (observed)

It extends `../mut/oracle.py`. The meaning of the new calls was written from LANGUAGE_SPEC.md. `SMALL=1` makes programs with one call, in
which all values that the function gets and all final values are in the result.

| `run` | Any program | One call |
|---|---|---|
| Programs | 5,225 | 5,376 |
| Runs compared with `trothck` | 146,096 | 129,024 |
| Runs compared with `troth run` | 134,072 | 129,024 |
| Calls entered with an element | 23,932 | 8,847 |
| ... of them with two of one array | 2,491 | 930 |
| Calls that fault at an element: `bounds` | 9,799 | 7,304 |
| Calls that fault at an element: `assert` | 1,927 | 801 |
| Calls whose arguments change the array of an element | 9,578 | 4,052 |
| Values that an earlier argument changed | 1,931 | 1,096 |
| Values that a later argument changed | 2,017 | 1,010 |

| `prove` | Any program | One call |
|---|---|---|
| False claims, in programs that enter a call with an element | 2,524 | 1,791 |
| False claims in other programs | 6,608 | 1,605 |
| Programs that fault at an element | 920 | 652 |
| Programs with another fault | 268 | 271 |
| True contracts, with an element: accepted | 660 | 450 |
| True contracts, with an element: refused | 0 | 0 |
| True contracts, without: accepted | 1,724 | 422 |
| True contracts, without: refused | 3 | 0 |

- No disagreement in the final blocks. All 1,110 programs with an element whose contracts are true were accepted, so the refusals mean
  something.
- None of the 4,315 false claims in programs that enter such a call was accepted, and none of the 1,572 programs that fault at an element.
- **Would it notice?** I gave the oracle four wrong meanings. In 300 programs of the first kind and 400 small ones, it disagrees 0 times
  with the right meaning, 12 and 236 times with values before indices, 19 and 62 times with `assert` before `bounds`, 122 and 532 times
  with the index evaluated once more after the call, 175 and 126 times with no check that two elements differ.
- **Errors of my own.** The first version hardly noticed a wrong order, which is why there are small programs. All disagreements on the
  way were errors in the oracle: it is from before decision 13 (a claim with an index outside is false), it wrote `a[-1]` twice, it used
  an `i8` as an `i64`, and one of its counters evaluated an argument twice. I looked at examples of each kind, corrected the oracle, and
  ran the same seeds again, without a disagreement.

```sh
python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/pairs.py
python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/oracle.py run 30000 31000             # up to 36000
SMALL=1 python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/oracle.py run 1000 3000       # up to 7000
python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/oracle.py prove 10000 10500           # up to 14000
SMALL=1 python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/oracle.py prove 1000 1500     # up to 3000
WRONG=order python3 tools/limit.py --seconds 60 4 python3 research/reviews/elements/oracle.py run 0 300       # must disagree
OLD=COPY_OF_a95ecd3 python3 tools/limit.py --seconds 85 4 python3 research/reviews/elements/same.py 0 200     # and 200 900
(cd formal && python3 ../tools/limit.py --seconds 85 4 lake env lean ../research/reviews/elements/Places.lean)
```

## Not checked

- The proofs line by line. I read the definitions, the statements and the lowering, and relied on Lean and `audit.sh` for the rest.
- Random programs with loops for `troth prove`. Loops with invariants were only tried by hand, in four pairs.
- Termination, beyond three pairs with recursion.
- Whether the tests of the repository notice bugs. I planted none in the compiler, and didn't run `cargo test`.
- That passing a pointer does the same as copying. No theorem says so, and `interp.rs` is the only thing that does it.
- More than 6 calls with 32 elements, or what happens when memory runs out there.
- `gen.rs` beyond reading it, and any system but macOS.
