# Reading the Lean

For somebody who knows Lean and has never seen Troth. This page is about one question: **do the theorems say what the
[README](../README.md#what-is-proved) says?** 24 lines of statements and about 570 lines of definitions decide that, and about 200 lines that read
the input. `formal/` has 13,400. The rest is proofs, which Lean checks, and a checker that the theorems are about.

- **Don't trust the comments**, neither those in the Lean files nor this page. Lean checks that the proofs fit the definitions. Nobody
  but a reader can say whether a definition is the right one. So take a sentence from here, and see whether the code does that.
- **If the Lean and a document disagree, that is a finding**, whichever is wrong. SOURCE.md says that the Lean counts then. That is for people who use Troth, not for you.
- **Names.** The namespace `Troth.Src` is about source programs, and left out here: `Fn.post` is `Troth.Src.Fn.post`. What is in `Main.lean` has no namespace. Names from core, the smaller
  language that programs are translated to, are written in full, because many exist twice: `Troth.Fn.post` is another definition. `Statements.lean` opens `Troth`, so the first one begins with Src there.

## From the README to the theorems

A program `S` is a list of functions. `runFn S n i args` runs function `i` with fuel `n`. `cs` are certificates from a search that nobody trusts.

| README | Theorem | Where |
|---|---|---|
| If `trothck` accepts a program | all | `S.check cs = true` |
| for all inputs that satisfy `requires` | all | `Fn.pre`. Also `argsFit`, which the README doesn't mention: the inputs have their types |
| no run faults | `source_sound` | The case `.fault _ => False`, for any fuel |
| if a function returns, `ensures` holds | `source_sound` | The case `.done`. The result has its type, too |
| every `prove`, invariant and `requires` that the run comes to is true | `source_claims` | An audited run evaluates them. It is never `broken`, and otherwise the same run |
| a function reported as `total` does return | `source_total` | Its hypothesis is `f.dec.isSome = true`. `troth` prints `total` for a proved function whose tree has a `dec`, and no theorem is about that step |

`runFn_mono` says that more fuel never changes an outcome, so "for any fuel" isn't a trick. A theorem can be true and say less than it seems, in three ways:

1. **A hypothesis is too strong.** Then it is about fewer programs or inputs than you think.
2. **A conclusion is too weak.** A fault that counted as `timeout` would be allowed, and so would a false contract that no audit evaluates.
3. **A run isn't what a program does.** Then everything is proved, about another language.

## What to read, in this order

| | Where | Lines |
|---|---|---|
| 1 | `Statements.lean`: the first four `example`s, from `runFn_mono` to `source_total` | 24 |
| 2 | `Syntax.lean`: `Troth.Op` and `Troth.Cmp`. `Semantics.lean`: `Troth.maxLen`, `Troth.Op.eval`, `Troth.Op.isDiv`, `Troth.Cmp.eval`, `Troth.Fault`, `Troth.inRange`, `Troth.inBounds`, `Troth.getI`, `Troth.setI`, `Troth.allInRange` | 40 |
| 3 | `Source.lean`, all but its header | 534 |
| 4 | `Main.lean`: from `Sexpr` to `readProg` without `readTy`, `readTerm`, `readTable` and `readForm`, then `load`, and in `main` the branch for `check` | 190 |
| 5 | The examples in `Statements.lean` after the theorems. Lean checks these small cases whenever it compiles the file. Those about audits and about places say exactly what is meant. The others only if you like | 190 |
| 6 | For `troth serve` and `troth build`: the four theorems about a loop (32 lines), and the definitions in `Serve.lean` and `Link.lean`. Also the loop of `trothck serve` in `Main.lean`, which isn't in the number | 92 |

The numbers are from 5e9c974. They are computed: [Reading.lean](../research/models/Reading.lean) starts at the theorems and follows
types and definitions, but no proofs. It prints the names for each step, and fails if this page leaves out a definition of steps 2, 3 or 6.

**Why the checker isn't on the list.** `Prog.check` rests on 1,500 lines more. But `S.check cs = true` is a hypothesis. The theorems are proved for this
function, whatever is in it, and `trothck` evaluates the same function and reports whether it was true. With a wrong body, it might accept
odd programs or none, but what the theorems say about those that it accepts would hold. `Troth.Cert`, the type of `cs`, is left out for the
same reason. You do have to see that `main` calls this function, on the tree that it read, and that the exit code comes from it. If a run is defined wrongly, `Prog.check` may still refuse the programs for which that matters. Then no run of `trothck` shows the mistake, and it is one all the same. All other hypotheses have to be read, above all `argsFit`, `Fn.pre`, `Fn.stepShape` and
`Spec.within`: if one asks for more than it seems, the theorem says less.

**Do you need core?** Not for the claims of the README. Of `Syntax.lean` and `Semantics.lean`, that takes only what step 2 names. The rest is for two other questions:

- Why may `trothck run` run the core program? `source_run`, 294 lines more.
- Is each step between right? That is for whoever wants to check the lowering too: `Troth.verified_sound`, `Troth.verified_claims`, `Troth.verified_total`, `Troth.type_safety`, `Troth.erasure`,
  `Troth.Cert.check_sound`, `Troth.Fn.obs_sound` and `Troth.wp_safe`, 139 lines after those. [CORE.md](specification/CORE.md) describes core.

## What the definitions should say

First what each should be, then *what would be wrong* if it weren't. The owner of the project has accepted [seven rules](../PROGRESS.md#reviews), and the numbers in
brackets are theirs. [SOURCE.md](specification/SOURCE.md) has the details.

### Numbers and faults (1)

- **`Troth.Op.eval`, `Troth.Cmp.eval`** (and `Troth.Op`, `Troth.Cmp`): integers without limits. `/` and `%` round toward zero, as `Int.tdiv` and `Int.tmod` do: -7 / 2 is -3, and -7 % 2 is -1.
  *Code and contracts share this function. If it rounded down, both would do so, and every proof would still say that they agree.*
- **`Prim`, `Prim.eval`, `fit`, `Troth.inRange`, `Troth.Op.isDiv`**: an operation gives a value, a fault, or `none` if its operand is of the wrong kind. (`pick` and `collectRows` take anything.) The range includes both ends. Faults are: a result outside of
  the range, also of `cast`; a divisor 0; a remainder whose quotient, rounded in the same way, doesn't fit, as in -128 % -1 for `i8`; an index outside; a length below 0 or above `Troth.maxLen`.
  Nothing else checks a range: not an assignment, a literal, `fill` or `collect`. Ill-typed trees are refused before, and the theorems promise types for results and final values, not for local variables.
  *Whatever gives a value here instead of a fault is missing from "no run faults".*
- **`Troth.inBounds`, `Troth.getI`, `Troth.setI`, `rowAt`**: indices go from 0 up to but not including the length. Outside, a read gives 0 or `none`, and a write changes nothing.
  *`Int.toNat` makes 0 of -1. So each needs its own test for negative numbers, or `a[-1]` is `a[0]`.*
- **`Troth.Fault`**: `stuck` stands for an ill-typed program. `source_sound` excludes it like the others.

### Types and values

- **`Ty`, `Val`, `Elem`**: `(a, b)` is `pair a (pair b unit)`, an enum is a tree of `sum`, and a `bool` is 0 or 1. An `Elem` is what an array of structs can hold.
- **`Val.hasTy`, `Elem.hasTy`, `argsFit`, `Troth.maxLen`**: every integer in its range, every array at most 2^63 - 1 long, and as many arguments as parameters.
  *These are a hypothesis for arguments and a claim about results. If a right value of an enum never had its type, nothing would be said about calls with one.*
- **`Elem.val`, `Val.elem`, `tuple`, `Val.comps`, `Val.nth`, `Val.fst`, `Val.snd`, `Val.ints?`, `Elem.part`, `Elem.put`**: conversions and parts. In a way, `false` is the first part and `true` the second. `Elem.put` keeps everything outside of the way.
  *Otherwise `a[i].x = 1` changes another field.*
- **`Val.toInt`, `Val.toArr`, `Val.toRows`**: 0 or an empty array for any value of another kind.
  In the same way, `Env.get`, `Val.fst`, `Val.snd`, `Val.nth` and `Val.elem` give `unit` for what doesn't fit, and `Place.write` to a variable that doesn't exist does nothing.
  *That could hide a type error in a contract: `cmp .eq` of two arrays is always true. `trothck` refuses such a tree. The front end uses `same` there.*
- **`ofBool`, `Val.truth`, `Val.truth?`, `Ty.default`**: true is anything but 0. A variable starts as 0, as an empty array, or as a left value.

### Variables and places (4)

- **`Env`, `Env.get`, `Place`, `Place.read`, `Place.write`**: variables have numbers, first the parameters by value, then the `&mut` ones, then the others. A write changes the place and nothing next to it.
- **`Place.parts`, `Place.path`, `Place.meets`, `Place.whole`, `Place.overlap`, `apart`**: `&mut` means copy in, copy out. So no place of a call may be another one or a part of it, in either order, for any two of them, not only for neighbours. An array overlaps with its element, and
  an element with the variable that has its index. Two elements of one array count as apart here, and are left to `clashes`. *If two places overlapped, the copy that is written last would undo the other, without a fault. After `f(&mut i, &mut a[i])`, the new `i` would decide which element is written.*
- **`clashes`**: for every two elements of one array in the list, not only those with the first place, the pair of their index variables, unless the parts are apart. `a[i].x` and `a[j].y` are apart. `a[i]` and `a[j].x` aren't, in either order.
- **`Place.inside`, `Place.check`**: `stuck` if the places can't go together. Then `bounds` if any element doesn't exist. Then `assert` if two indices that clash are equal. *Without the last one, `swap(&mut a[i], &mut a[i])` would be fine, and one of its two changes lost.*

### Contracts (2, 5)

- **`Spec`, `Spec.eval`, `Spec.holds`, `Ty.zero`**: a total function that never faults. An index outside gives 0, or a struct of zeros. `a / 0` is 0, and `a % 0` is `a`. (The front end refuses such a divisor, and demands that no index is outside. That is
  [tested, not proved](decisions/0013-indices-in-contracts.md).) `same` is equality in Lean, and `perm` is `List.Perm`, for structs about whole ones. `ite` takes its first branch if the condition is true, and `case` for a left value. Either branch of a `case` sees what is inside as `arg 0`.
- **`Troth.allInRange`**: every integer from `lo` up to but not including `hi`, and true if there is none. *If it stopped one early, "sorted" would say nothing about the last element.*
- **`View`**: `vars` are the values now and `old` those on entry. The innermost quantifier is `bound 0`. The body of a `spec fn` (`app`) sees its argument and nothing else.
- **`Fn.pre`, `Fn.post`, `Fn.refs`**: `requires` sees the arguments. In `ensures`, a parameter by value means its value on entry, also if the body changed it. A `&mut` parameter means its final value, and `old` the one on entry.
  *With the final value of a parameter by value, `ensures { result == n }` could be met by a change of `n`.*

### Runs (3, 4, 6)

- **`Exp`, `Fn`, `Prog`, `Exp.run`**: from left to right. `and` and `or` stop early. `ite` and `case` run only one branch, the first for true and for a left value. A `store` evaluates the index and the value, and then checks the bounds. A `call` evaluates the arguments by value, checks the places, reads them, runs the function,
  and writes the final values back. *If the places were read first, `f(&mut x, g(&mut x))` would lose what `g` did.* The program ignores `prove`, invariants and measures.
- **`Out`, `Out.andThen`, `Out.test`**: everything but `ok` ends what is around it. *If a run went on after a `ret`, or a fault got lost, this is where.*
- **`rounds`**: the invariant is judged whenever the loop is about to evaluate its condition, so also before the condition is false and the loop ends.
  *Code after a loop relies on that last time. If it weren't judged, nobody would notice an invariant that is false when the loop ends.*
- **`Fn.entry`, `Fn.finals`, `Out.toEnd`, `End`**: the parameters and then the other variables. A function ends with a value and what its `&mut` parameters hold, in the same way at a `return` and at the end of its body.
- **`runWith`, `runFn`**: `timeout` should come from used-up fuel and nothing else. Only `runWith` and `rounds` make one, both at fuel 0. Search `Source.lean` for `timeout`. *`source_sound` allows a `timeout`. A failed `assert` that ended as one would pass.*
  A function that doesn't exist is `stuck`. `runFn` is `runWith false`, where no contract has any influence.

### Audits, and what a measure gives (6, 7)

Of the first four theorems, only `source_claims` depends on `judge`, `Fn.admits`, `Fn.approves` and the invariant in `rounds`. A normal run never looks at a contract, so a theorem about normal runs can't say that a `prove` is true. That is what `runWith true` is for. It ends as `broken` at the first contract that is false.

- **`Fn.admits`**: when a function is called, the types of the arguments and `requires`. This is what `requires` means for a call: not a check when the program runs, but a claim that the audit judges.
- **`judge`**: every `prove` and invariant, with the variables as they are now, and `old` as on entry to this function.
- **`Fn.approves`, `End.only`**: when it returns, the types of the result and of the final values, and `ensures`.
- *If one of these were always true, or if `runWith true` ran the functions that it calls with `false`, `source_claims` would hold and say less.* The first examples in `Statements.lean` have a false `prove`, invariant, `requires` and `ensures`, each in a program that runs without a fault.
- **`source_total`**: a function with a measure returns, for some fuel. So by `runFn_mono` it does for any larger one. Nothing is said about how long it takes, or about the numbers that `decreases` names. Without a measure, a function may run forever, and then `ensures` says nothing.

### A step in a loop

- **`Fn.stepShape`**: by value, a state and an input. The result is a new state of the same type and an output. *It is a hypothesis: if it were too strict, the theorems would be about fewer programs.*
- **`serveOne`, `Troth.Src.serve`, `Stop`**: judges the types and `requires`, calls `step`, and passes the *new* state on to the next call. The four ways to end should be told apart: no more inputs, refused, out of fuel, and anything else.
- **`Allowed`, `Ran`**: `Allowed` is about the contract of `step` only, for some states. `Ran` is about the calls that were made. `serve_exact` ties the outputs to these, and `serve_sound` alone doesn't.
- **`startStep`, `stepStep`, `Spec.within`**: `linked_enough` needs two functions in the program, `step` after `start` and `step` after `step`, with any inputs. `requires` of the second one is that of `step`. They should be what `step.rs` adds. Nothing proves that.

## What runs and no theorem covers

`Main.lean` reads the tree and sets the exit code. A program that is read wrongly is another program, and the proof is then about that one. Most of the readers are `partial`, so nothing can be proved about them as they are.

- **`parse`, `Sexpr`, `Read`, `nat`, `int`, `list`, `side`, `bad`**: text to nested lists. Anything odd is an error and never a default. (`Sexpr.text` is for messages.)
- **`readProg`, `readFn`, `readExp`, `readSpec`, `readPlace`, `readSrcTy`, `op?`, `cmp?`**: compare each line with the constructor in `Source.lean` and the grammar in [SOURCE.md](specification/SOURCE.md#text-format). *If two parts of the same kind changed places, such as the branches of
  `ite`, or `req` and `ens`, nothing in Lean would notice.* The two places of a `case` are the easiest to miss: the first is for a left value, and the grammar only says `place place`. In `readFn`, `vals` is the number of parameters by value.
- **`load`, `main`**: the branch for `check` loads the tree once, and `S.check cs` decides between 0 and 1. The lines with a verdict come from another computation and are messages. A missing certificate gives 1, and every error 2.
  0 means "verified" here. `types`, `core`, `vcgen`, `run` and `refute` also end with 0, and it doesn't mean that there.
- **The loop of `trothck serve`**, only for step 6: it should refuse a program for which `S.check cs` is false, take the functions with the names `start` and `step`, compare their types, and judge `requires` of `start`. Then, for each chunk of input,
  one `serveOne` with the state that the last one returned, and its output written once. It ends after the empty chunk. The theorems are about `Troth.Src.serve` on a list, and that this loop does the same is trusted.

The step from the text of a program to the tree is Rust, and [trusted](../SOUNDNESS.md#trusted) as well.

## Experiments

For doubts about a definition, evaluate it. `troth run` is a second interpreter in Rust and shows nothing about the Lean, and `trothck run` runs the core program. This runs the definition itself, on a tree that `Main.lean` read:

```sh
cat > /tmp/last.troth <<'EOF'
fn main(n: u8) -> u8 {
    let mut i: u8 = 0;
    while i < n invariant { i < 3 } { i = i + 1; }
    i
}
EOF
troth tree /tmp/last.troth > /tmp/last.tree
cat > /tmp/look.lean <<'EOF'
import Main
open Troth.Src
#eval do
  let S ← load "/tmp/last.tree"
  for n in [2, 3] do IO.println s!"{repr (runFn S 100 0 [.int n])}  {repr (runWith true S 100 0 [.int n])}"
EOF
(cd formal && lake env lean /tmp/look.lean)
```

```
Troth.Src.End.done (Troth.Src.Val.int 2) []  Troth.Src.End.done (Troth.Src.Val.int 2) []
Troth.Src.End.done (Troth.Src.Val.int 3) []  Troth.Src.End.broken
```

For `n = 3`, the invariant is false only the last time. Without a program, after the same first two lines, and with the results in short:

```lean
#eval [(-7, 2), (1, 0), (-128, -1)].map fun (a, b) => Prim.eval (.bin .mod (-128) 127) (.pair (.int a) (.int b))
-- -1, then the faults divZero and overflow
def V : View := { vars := [.arr [5, 6], .arr [6]], old := [] }
#eval [Spec.idx (.var 0) (.lit 1), .idx (.var 0) (.lit 2), .idx (.var 0) (.lit (-1))].map (·.eval V)          -- 6, 0, 0
#eval [Spec.bin .div (.lit (-7)) (.lit 2), .bin .div (.lit 7) (.lit 0), .bin .mod (.lit 7) (.lit 0)].map (·.eval V)   -- -3, 0, 7
#eval [Spec.all (.lit 0) (.lit 2) (.cmp .lt (.bound 0) (.lit 2)), .all (.lit 0) (.lit 3) (.cmp .lt (.bound 0) (.lit 2)),
  .all (.lit 3) (.lit 0) (.lit 0)].map (·.eval V)                                                             -- 1, 0, 1
#eval [Spec.cmp .eq (.var 0) (.var 1), .same (.var 0) (.var 1)].map (·.eval V)                                -- 1, 0
```

**What does `partial` mean?** This verifies, because it never returns:

```
$ cat /tmp/spin.troth
fn spin() -> u8
    ensures { result == 0, result == 1 }
{
    while true { }
    0
}
$ troth prove /tmp/spin.troth
spin  proved       partial  2/2 obligations  1/1 samples satisfy `requires`, 1 didn't finish
    warning: no sample finished. If the function never returns, its contract says nothing
/tmp/spin.troth: verified, trothck accepted 2 of 2 obligations
```

**Does the exit code depend on the program?** Export a proof, change the contract in the tree, and check it again:

```
$ cat /tmp/add.troth
fn add(x: &mut u8, mut k: u8)
    requires { x + k <= 255 }
    ensures { final(x) == old(x) + old(k) }
{ x = x + k; k = 0; }
$ troth prove /tmp/add.troth --evidence /tmp/add > /dev/null
$ trothck=formal/.lake/build/bin/trothck
$ $trothck check /tmp/add/program.tree /tmp/add/program.certs; echo $?
(verdict 0 1 overflow ok)
(verdict 0 3 postcondition ok)
0
$ sed 's/(ens (same/(ens (lt/' /tmp/add/program.tree > /tmp/less.tree
$ $trothck check /tmp/less.tree /tmp/add/program.certs; echo $?
(verdict 0 1 overflow ok)
(verdict 0 3 postcondition rejected)
1
$ sed 's/(old 0)/(var 0)/' /tmp/add/program.tree > /tmp/entry.tree
$ $trothck check /tmp/entry.tree /tmp/add/program.certs; echo $?
(verdict 0 1 overflow ok)
(verdict 0 3 postcondition ok)
0
```

The last one is rule 5: in `ens`, `var 0` is the value of `k` on entry, although the body sets it to 0.

## The rest, without reading it

[`formal/audit.sh`](../formal/audit.sh) builds everything from the sources, gives every declaration to Lean's kernel a second time, and fails if a theorem of `Statements.lean` says something else or uses an axiom other than
`propext`, `Classical.choice` and `Quot.sound`. It refuses unfinished proofs, compiled code that differs from the definitions, and metaprogramming, and it compares `trothck` with what the sources give.
It is a guard against mistakes, not against somebody who may change these files. [SOUNDNESS.md](../SOUNDNESS.md) says what it covers.

[What the theorems don't say](../SOUNDNESS.md#what-the-theorems-dont-say) is a list of its own. Read it before you conclude something about running programs, native code, or the text of a program.

## If you find something

- **A definition isn't what this page, [SOURCE.md](specification/SOURCE.md) or [LANGUAGE_SPEC.md](../LANGUAGE_SPEC.md) say, or isn't what you would expect**: [open an issue](https://github.com/sxtj/troth/issues/new/choose).
  Helpful are the name of the definition, the commit, the smallest `#eval` or program that shows it, and what you expected.
- **`troth prove` accepts a false contract**: a public issue too, as [SECURITY.md](../SECURITY.md) says.
- **Nothing**: please say that as well, with the commit and what you read. Nobody independent has reviewed Troth yet.
