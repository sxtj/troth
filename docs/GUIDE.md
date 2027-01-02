# Guide

How to verify a first program, what the commands do, and what to do when a proof fails. The output below is copied
from real runs. [LANGUAGE_SPEC.md](../LANGUAGE_SPEC.md) has the whole language.

- [A first program](#a-first-program)
- [Commands](#commands)
- [A program in several files](#a-program-in-several-files)
- [When a proof fails](#when-a-proof-fails)
- [Is the contract strong enough?](#is-the-contract-strong-enough)
- [Contracts that stay as they were approved](#contracts-that-stay-as-they-were-approved)
- [Evidence](#evidence)
- [When a tool fails](#when-a-tool-fails)

## A first program

Save this as `count.troth`:

```troth
/// How many elements of `a` are zero.
fn zeros(a: [i64]) -> u64
    ensures { result <= a.len() }
{
    let mut n: u64 = 0;
    let mut i: u64 = 0;
    while i < a.len() {
        if a[i] == 0 { n = n + 1; }
        i = i + 1;
    }
    n
}
```

`ensures` is a promise about the result. `troth run` runs the function, and `troth prove` tries to prove the
promise:

```
$ troth run count.troth zeros '[0,5,0]'
2
$ troth prove count.troth
count.troth:8:28: error[overflow]: the result might not fit its type (no proof found)
            if a[i] == 0 { n = n + 1; }
                               ^^^^^
    to prove: 0 <= n + 1 && n + 1 <= 18446744073709551615
    known: a: [i64]
    known: n: u64
    known: i: u64
    known: i < a.len()
    known: 0 <= i && i < a.len()
    known: a[i] == 0
count.troth:11:5: error[postcondition]: `ensures` might not hold here (no proof found)
        n
        ^
    to prove: n <= a.len()
    known: a: [i64]
    known: n: u64
    known: i: u64
    known: a.len() <= i
zeros  unproved     unknown  3/5 obligations  300/300 samples satisfy `requires`
count.troth: NOT verified, trothck accepted 3 of 5 obligations
```

The program is right, but the proof doesn't know enough. After a loop, only its condition and its **invariant** are
known, and this loop has no invariant. The lists under `known` show what is missing: nothing connects `n` with `i`. So
say it:

```troth
    while i < a.len()
        invariant { i <= a.len(), n <= i }
    {
```

```
$ troth prove count.troth
zeros  proved       partial  11/11 obligations  300/300 samples satisfy `requires`
count.troth: verified, trothck accepted 11 of 11 obligations
```

`partial` means that the promise holds if the function returns, but not that it does. A **measure**, a number that gets
smaller in every round and never negative, shows that too:

```troth
    while i < a.len()
        invariant { i <= a.len(), n <= i }
        decreases a.len() - i
    {
```

```
zeros  proved       total    14/14 obligations  300/300 samples satisfy `requires`
```

[examples/](../examples/README.md) has larger programs to read next.

## Commands

| Command | What it does |
|---|---|
| `troth check FILE` | Parses the file and checks its types. Doesn't look at contracts |
| `troth run FILE [FUNCTION] [ARG..]` | Runs `main` or another function. Arguments are integers, `true`, `false`, or arrays like `'[1,2,3]'`, in quotes because of the shell. Prints the result, then the final values of `&mut` parameters |
| `troth prove FILE` | Verifies all contracts of the file, and runs each function on 300 sample inputs, or once without parameters. Where `requires` rules most of them out, some come from calls and results in runs of the program |
| `troth contracts FILE FUNCTION..` | Prints the contracts of these functions, and the types, constants and `spec fn`s that they use |
| `troth prove FILE --approved APPROVED` | Also proves that the program still meets the contracts in APPROVED, see [below](#contracts-that-stay-as-they-were-approved) |
| `troth mutate FILE` | Changes the program in small ways and reports which changes the contracts allow |
| `troth tree FILE` | Prints the typed source tree, which is what the proof is about |
| `troth core FILE` | Prints the core program that `trothck` makes of it |
| `troth serve FILE [--partial]` | Verifies the file, then runs its functions `start` and `step` on standard input and output, see [below](#programs-that-read-and-write) |
| `troth build FILE PROGRAM [--no-copies]` | Verifies the file, then makes a native program that runs `main`, or `start` and `step`. Needs `rustc` 1.88 or newer, and is tested with 1.90. An experiment: that the program does the same as the source is tested, not proved. Says where the program [copies an array](#where-a-program-copies-an-array) |

Exit codes: 0 for success, 1 for a program that was rejected, wasn't proved or faulted, and 2 if the command itself went
wrong, for example because `trothck` is missing. A native program has the same ones, 3 if it is out of memory or stack, and 101
if something happens that shouldn't. Its arrays may take 4 GB together, or as many megabytes as `TROTH_MEMORY_MB` says.
If `troth build` refuses a file, an earlier PROGRAM stays as it was.

`troth check` and `troth prove` take `--json`, for editors and other tools. Errors have stable codes such as
`type-mismatch`:

```
$ troth check type.troth --json
{"status":"rejected","diagnostics":[{"code":"type-mismatch","message":"expected i64, found u8","line":1,"col":22,"end_line":1,"end_col":27}]}
```

The `status` is `ok` or `verified` after success, `unproved` or `rejected` if not, and `failed`, with a `message`, if the command itself went wrong.

## A program in several files

Every command takes several files in place of FILE: the first argument, and all that follow it and end in `.troth`. Together they are one program. The order doesn't matter for the proof, and each file can use every name of the others. That is also a way to keep a proof about a program apart from it:

```
$ troth prove examples/loops/matching.troth research/models/sums/one_text.troth
...
twice        proved       total    211/211 obligations  100/300 samples satisfy `requires`
file examples/loops/matching.troth
file research/models/sums/one_text.troth
2 files: verified, trothck accepted 2892 of 2892 obligations
```

**Look at the list of files.** If you forget one that the others need, you get an error such as `undefined-function`. If nothing needs it, what it says isn't checked, and only the list shows that. A name that two files define is the error `duplicate-name`, so no file can replace what another one means. But a file with a function `main` changes what `troth build` makes of a program with `start` and `step`: `main` goes first.

With several files, JSON has `files` in place of `file`, and each diagnostic and each obligation has a `file` of its own:

```
$ troth check limit.troth add.troth --json
{"status":"rejected","files":["limit.troth","add.troth"],"diagnostics":[{"code":"type-mismatch","message":"expected i64, found u8","file":"add.troth","line":1,"col":22,"end_line":1,"end_col":27}]}
```

The file for `--approved` is always one, and no part of the program. An error in it that is found before the proof comes with its name as `file` next to `status`, as with one file.

## Where a program copies an array

Arrays are values, so `let b = a;` gives `b` its own elements. A native program doesn't copy them if nobody needs `a` any more. Where it does, `troth build` says so:

```
$ troth build examples/array_ops.troth array_ops
...
examples/array_ops.troth:125:16: note: this copies an array, because it is read again later
```

`reverse(a)` changes its parameter, and `a` is read again after it. One such place makes the array up to ten times slower wherever it goes ([times](../BENCHMARKS.md#native-code)), so it can be worth it to read what you need before the call. Passing `&mut a` copies nothing. With `--no-copies`, each such
place is the error `array-copied`, and there is no program. [MOVES.md](design/MOVES.md#step-1-notes) has the other two reasons, and what isn't noted.

## Programs that read and write

[upper.troth](../examples/loops/upper.troth) makes small letters large, and proves it for every byte:

```
$ echo hello | troth serve examples/loops/upper.troth
HELLO
$ troth build examples/loops/upper.troth upper
$ ./upper < README.md
```

It has a function `start`, which makes the first state, and `step(s, input)`, which returns the next state and what to write. An empty `input` is the end, so a program that
writes something at the end does it there, as [count.troth](../examples/loops/count.troth) does. What `step` may assume about the state goes into its `requires`, and what `start` and
`step` return has to say the same in `ensures`. Don't rely on how the input is cut into pieces: `troth serve` passes on at most 1,024 bytes at a time and a native
program 64 kB, and from a terminal it is a line.

`troth serve` runs the Lean semantics, which is slow: about 240 kB per second for `upper`. It ends with exit code 0 at the end of the input, 1 if the program isn't proved or a `requires` is
false, and 2 if something else went wrong. The report of a failed proof goes to standard error.

## When a proof fails

A failed proof doesn't say that the program is wrong. It says that nobody found a proof. Go through these in order.

**1. Is there a counterexample?** Then the program or the contract is wrong. The line comes from a real run:

```
first  unproved     unknown  0/1 obligations  300/300 samples satisfy `requires`
    counterexample: a = []: fault: bounds
```

Repeat it with `troth run first.troth first '[]'`. Either handle the case in the code, or rule it out with
`requires { a.len() > 0 }`. No counterexample means little, since there are only 300 small samples.

**2. Compare `to prove` with `known`.** `known` is everything that the proof may use, and what isn't there isn't known,
even if it is obvious from the code. Ask which fact is missing, and then where it should come from:

| Error | What it usually needs |
|---|---|
| `overflow` | A bound in `requires`, or in the invariant for a variable that a loop changes |
| `bounds` | `i < a.len()`. After a loop that changes `a`, the invariant must repeat `a.len() == old(a).len()` |
| `mut-overlap` | `i != j` for the elements `a[i]` and `a[j]` that a call changes |
| `array-lengths` | A smaller function. Troth adds this claim itself, that the fields of an array of structs are equally long, and it only fails after very many branches |
| `div-zero` | A `requires`, or an `if` around the division |
| `inv-entry` | The invariant is false before the first round, often because of an empty array |
| `inv-step` | The invariant is too weak to prove itself. Add what the body relies on |
| `postcondition` | The invariant, together with the negated loop condition, doesn't imply `ensures` |
| `precondition` | The caller doesn't know that the called function's `requires` holds |
| `decreases` | The measure doesn't get smaller on some path, or could be negative |
| `assert`, `prove` | The claim itself isn't known here |

**3. After a call, only `ensures` is known.** The proof never looks into the body of the called function. If a fact
about its result is missing, add it to that function's `ensures`.

**4. Narrow it down with `prove`.** `prove P;` in a function body asks for a proof of `P` at that place, and `P` is known
after it. It never runs. Put one in the middle of the function: if it fails, the problem is above it. A `prove` that
holds also helps the search, as an intermediate step.

**5. Look for common traps.**

- Write `old(p)` in `ensures` for the value of a `mut` parameter on entry. For a `&mut` parameter, `final(p)` is the value
  that the caller gets back.
- After `f(&mut s)`, nothing is known about `s` but what `f` ensures. If `f` leaves a field alone, its `ensures` has to say so:
  `final(s).id == old(s).id`. Passing only the field or the element that changes, as in `f(&mut s.count)` or `f(&mut a[i])`,
  avoids that.
- For an array of structs, say what stays with whole elements, as in `final(a)[k] == old(a)[k]`. A claim about each field can miss one. After `a[i].x = 1;`, the search knows that the other fields and elements are as before.
- `swap` isn't built in: `fn swap(a: &mut i64, b: &mut i64) ensures { final(a) == old(b), final(b) == old(a) } { let t = a; a = b; b = t; }`.
- `swap(&mut a[i], &mut a[j])` needs `i != j`, or the error is `mut-overlap`. If they can be equal, write
  `if i != j { swap(&mut a[i], &mut a[j]); }`. `swap(&mut a[i].x, &mut a[j].y)` doesn't need it: different fields are apart.
- To swap two structs, move whole elements, as in `let t = a[i]; a[i] = a[j]; a[j] = t;`. Then `permutation(a, old(a))` is found. After `swap(&mut a[i], &mut a[j])`, it isn't for elements with most enums ([limitations](../KNOWN_LIMITATIONS.md#language)).
- If a loop shifts elements, one of them is missing from the array until the end. Keep a second array in which that element moves along by swaps, and say how the two differ
  ([example](design/PERMUTATIONS.md#what-works-today)). Native code leaves that array out.
- If elements go to another array, as in a merge, keep an array `p` of the places where they come from. Say `b[k] == a[p[k]]`, and that no place is there twice, as in `forall k in 0..n: forall l in 0..k: p[l] != p[k]`. Then `permutation(b, a)` is found
  ([merge_sort.troth](../examples/merge_sort.troth)). If the last element is written after the loop, end with a `prove` that says it for all of them.
- Integers in contracts have no limit, so `a + b` can't overflow there. In code, it can.
- An index in a contract must not be out of bounds either. If nothing else rules it out, the contract has to:
  `result < a.len(), a[result] == 0`, or `result < a.len() ==> a[result] == 0`. An error whose goal looks like
  `result < a.len()`, though you never wrote that, comes from such an index.

**6. Maybe the search can't do it.** `gave up after too much work` and `a number was too large for the search` mean that the
search stopped, not that the claim is false. It is linear once products are multiplied out, so it doesn't find
`2*a*b <= a*a + b*b`, for example. Smaller functions and a `prove` in between help.
[KNOWN_LIMITATIONS.md](../KNOWN_LIMITATIONS.md) lists what doesn't work.

## Is the contract strong enough?

A proof is only as good as its contract. Two things help to find weak ones.

`troth prove` warns if it can show that nothing satisfies `requires`, because then everything is true, and if none of its
samples does. Samples are made up, or come from runs of the program itself. So if a list has to be sorted, give the file a function that makes one, such as a `main`. It also warns if a function isn't proved to return and no sample run finished:

```
f  proved       total    1/1 obligations  0/300 samples satisfy `requires`
    warning: nothing satisfies `requires`, so this contract says nothing
```

`troth mutate` breaks the program on purpose and lists the changes that the contract doesn't notice:

```
$ troth mutate max.troth
max: 3 mutants, 2 killed by a run, 1 still meet the contract, 0 unknown
  survives: max.troth:5:8: `<=` becomes `<`
```

Look at each survivor. Here the change is harmless: for equal numbers it doesn't matter which one `max` returns. If a
survivor does something that you don't want, the contract is missing a clause.

### Sums, and numbers in a text

A contract has no sums and no recursion, but it can say that each step of a computation is right, if an array holds the values in between:

```troth
/// `sums[k]` is the sum of the first `k` elements of `a`.
spec fn are_sums(sums: [i64], a: [i64]) -> bool {
    sums.len() == a.len() + 1 && sums[0] == 0 && (forall k in 0..a.len(): sums[k + 1] == sums[k] + a[k])
}
```

Such an array is part of the result, or a local variable. It exists only if every value in between fits into its type. So with `are_sums` in a `requires`, nothing is proved about an `a` whose sums don't fit, and nothing warns about that. [digits.troth](../research/models/sums/digits.troth) proves in this way that a text is a number in decimal digits, and that it is only one number.
[SUMS.md](design/SUMS.md) says what that costs, and what the alternatives are.

## Contracts that stay as they were approved

Whoever can't prove a contract can make it weaker, and `troth prove` says "verified" again, about another claim. To notice that, keep a copy of the contracts that matter:

```
$ troth contracts account.troth deposit > account.contracts
$ cat account.contracts
struct Account { balance: u64, limit: u64 }
const MAX: u64 = 1_000_000;
spec fn ok(a: Account) -> bool { a.balance <= a.limit && a.limit <= MAX }
fn deposit(a: &mut Account, n: u64) -> bool
    requires { ok(a) }
    ensures {
        ok(final(a)),
        final(a).balance == old(a).balance + (if result { n } else { 0 }),
    };
```

Read it, and put it where whoever changes the program can't change it. **Otherwise it protects nothing.** In a repository, that can be a file with an owner in CODEOWNERS and a rule that asks for their approval.
From then on:

```
$ troth prove account.troth --approved account.contracts
deposit  proved       total    10/10 obligations  144/300 samples satisfy `requires`
the contracts in account.contracts, SHA-256 7563fc01f7a6edb4b628919e070b44f8c1bdc0722c9c7c9143928105bb2278a3:
deposit  proved       total    6/6 obligations
account.troth: verified, trothck accepted 16 of 16 obligations
```

`conditional` in place of `proved` means that the function itself meets the approved contract, but that a function that it calls isn't proved. Then nothing is verified either.

The program may word its contract in another way, make it stronger, or change its `spec fn`s, as long as the approved contract follows. `spec fn`s and constants of the approved file mean what they say there.
Functions that the file doesn't name are listed as `not in account.contracts`, and nothing says that their contracts stayed the same. So name what the outside uses, such as `main`, `start` and `step`: an approved function that nobody calls any more passes too.

| Error | What it means |
|---|---|
| `approved-requires` | The function may demand more than it did. Nobody found a proof that `requires` in the file is enough for the call |
| `approved-ensures` | It may promise less. Nobody found a proof that this clause follows from the new contract |
| `approved-type` | A `struct`, an `enum`, a parameter or the type of the result isn't the same any more, also if only the order of two fields changed |
| `approved-partial` | The function may never return. If that is fine, the file has to say `partial fn` |
| `approved-missing` | The program has no function with this name |
| `approved-empty` | The file has no function in it |

As with every failed proof, the first two don't say that the new contract is weaker. Often a clause of the approved contract, added to the new one, is enough. The others are found before any proof, by code that is tested and not proved.
`troth` can't know who wrote the file. Compare the SHA-256 if that matters. `troth build` and `troth serve` don't take `--approved`, so run `troth prove` before.

## Evidence

`troth prove FILE --evidence DIR` writes the source tree, the certificates, and a manifest that says what was proved,
what is trusted, and the hashes of all files. Anyone can check it again without `troth`:

```
$ troth prove count.troth --evidence ev
$ trothck check ev/program.tree ev/program.certs && echo accepted
```

The manifest has the name and the SHA-256 of the program's text as `source`, or as a list, `sources`, if there are several files. `trothck` is in `formal/.lake/build/bin`. It says nothing about the text of the program. For that, compare
the tree with what `troth tree` prints. The manifest isn't signed.

With `--approved`, the tree has more functions after those of the program: `deposit'` has the contract of `deposit` from the approved file, and only calls `deposit`. The manifest has the name and the SHA-256 of that file, and says what the certificates don't
show: that no function is gone and no type has changed.

## Proofs from the last run

For a large program, most of the time goes into the search for proofs. With

```
$ export TROTH_CACHE=~/.troth-cache
```

`troth prove`, `troth build` and `troth serve` keep the certificates of what was proved in that file, and search only for the rest. They also fit after most small edits, such as another `prove`, call or loop. `trothck` still checks all of them each time, so a wrong file costs time and proves nothing. Don't take one from somebody you don't trust: it can be made to take any amount of time, or so much memory that `troth` stops.

A certificate can still fit where the search finds nothing any more. So before you rely on a result elsewhere, as in CI or a release, run `TROTH_CACHE= troth prove FILE` once, which searches for everything. One file serves all programs, and you can delete it at any time. If `troth` is killed while it writes, a file such as `.troth-cache.8e6fb77411d9143e` stays, which you can delete too.

## When a tool fails

| Message or symptom | What to do |
|---|---|
| `can't find trothck` | Run `lake build` in `formal/`, or set `TROTHCK` to its path |
| `lake: command not found` | Install [elan](https://github.com/leanprover/elan), and add `~/.elan/bin` to `PATH` |
| `trothck .. was stopped, because it used more than 4096 MB` | The program is too large for the checker. Split it up, and avoid long array literals and many `if`s in a row |
| `.. isn't evidence from troth, was changed, or is left from an interrupted run` | `troth` doesn't delete files that it doesn't know. Move them away, or use an empty folder |
| `.. isn't a cache of troth` | `TROTH_CACHE` names a file with something else in it. Name another one |
| `note: trothck refused certificates from the cache` | The proof has started again without them, and they are gone from the file. If you haven't changed it, please report this as a bug |
| `stopped, because it used more than .. MB. Try again without TROTH_CACHE` | If that helps, the file is to blame. Delete it |
| It verifies here and not in CI | Try without `TROTH_CACHE`, see [above](#proofs-from-the-last-run) |
| `troth` was killed, and `trothck` still runs | Stop it with `pkill trothck` |
| `.. was accepted but fails on a sample. This is a bug in troth` | Please [report it](https://github.com/sxtj/troth/issues/new/choose) |

If you work on `troth` itself, see [Debugging](../CONTRIBUTING.md#debugging) in CONTRIBUTING.md.
