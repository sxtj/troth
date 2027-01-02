# Progress

State with first native code, programs that read and write, named constants, a parser of Troth in Troth, a matching engine, arrays of structs, enums and tuples, approved contracts, programs in several files, and a JSON parser, 2026-12-31. What is next: [ROADMAP.md](ROADMAP.md). Times: [BENCHMARKS.md](BENCHMARKS.md).

## What runs

`troth` parses and type checks a program, runs it, prints its typed source tree, searches for proofs of its
contracts, and has `trothck` check them. `trothck` lowers the tree to core and checks it there. It is compiled from the
Lean code that the soundness theorems are about. All ten programs in [examples/](examples) verify, with termination: 668 obligations.
So do the lexer and the parser of Troth, in Troth ([frontend/](frontend/README.md)), with 3,616 and 11,701. The compiler doesn't use them. The largest example is a [matching engine](docs/design/MATCHING_ENGINE.md), with 2,208: what a line does to the book is proved
completely, so that only one result is allowed, and so is what is written for it, and which lines are orders. That `step` does this for every line, and nothing else, is only tested. A [JSON parser](docs/design/JSON.md) in five files has 2,684 obligations: it accepts a text of up to 10^12 bytes exactly if [its specification of RFC 8259](examples/json/grammar.troth) calls it JSON, and writes the
same without white space. Both are proved about the whole input, in any pieces, from `start` through each `step` to the end.

- **Language**: integers of 8 to 64 bits, `bool`, named constants, byte literals, structs, enums and `match`, tuples, arrays of integers, of booleans, and of structs, enums and tuples of these, with creation and update, also of one field as in `a[i].x = 1`,
  functions with `&mut` parameters, also for elements and their fields as in `swap(&mut a[i].x, &mut a[j].x)`, loops, recursion, early return, `assert`.
- **Contracts**: `requires`, `ensures`, `invariant`, `decreases`, `prove`, `spec fn`, `old`, `final`, bounded `forall`
  and `exists`, `permutation`, also of structs.
- **Commands**: `check`, `tree`, `core`, `run`, `prove` (with JSON and exported evidence), `contracts` and `prove --approved`, which notice a contract that was made weaker ([decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)), `mutate`, `serve`, which runs a
  function `step` on standard input and output, and as an experiment `build`, which makes a native program through `rustc`. That is tested, not proved. It notes where the program copies an array, and with `--no-copies` refuses such a program.
- **Several files**: each of these commands takes several files as one program, as in `troth prove a.troth b.troth` ([decision 21](docs/decisions/0021-several-files-are-one-program.md)).
- **Proofs from the last run**: with `TROTH_CACHE=FILE`, `prove`, `build` and `serve` keep certificates, and search only for what none of them fits. `trothck` still checks all of them ([decision 22](docs/decisions/0022-certificates-are-kept-and-checked-again.md)). For the JSON parser, 4.9 instead of 26 seconds.

## What is proved

See [SOUNDNESS.md](SOUNDNESS.md) for the statements and what they leave out. In short: if `trothck` accepts a source
tree, no run that satisfies `requires` faults, results satisfy `ensures`, and functions with a measure
return. This includes the lowering to core, which was trusted Rust in the first milestone. Type safety of core and the
erasure of ghost code are proved too. So is what a function `step(state, input) -> (state, output)` does in a loop
over a list of inputs. The code that reads and writes isn't. `formal/audit.sh`: ok, with only `propext`,
`Classical.choice` and `Quot.sound`.

The step from the text of a program to its tree isn't proved. The next section is all there is for it.

## What is tested

| Test | Result |
|---|---|
| `cargo test` | 186 tests pass, 1 is skipped because it only prints times |
| Programs that must be rejected, with their error codes | 315 of 315 |
| Runs with a known result (`// run:` lines) | 390 of 390 |
| Examples with a wrong contract or a broken implementation | 48 of 48 rejected |
| Source interpreter against the Lean semantics of the source tree, 60,000 random programs with enums and `&mut` parameters: 541,000 runs, 700,000 values of contracts, 29,819 calls with `&mut` arguments inside of runs that returned | no difference |
| The same since contracts demand that no index is out of bounds, 12,000 random programs: 104,615 runs that ended, 139,968 values of contracts | no difference |
| The same since elements can be `&mut` arguments, 20,000 random programs: 174,589 runs that ended, 233,355 values of contracts. In runs that returned, 8,735 calls with `&mut` arguments, 1,553 of them with an element. 396 runs faulted because an element was there twice | no difference |
| The same since arrays can hold structs, 30,000 random programs: 260,955 runs that ended, 348,337 values of contracts. 29,664 runs that returned were in programs that read a struct from an array, 10,759 in programs that store one | no difference |
| The same since these arrays can hold enums, and elements and their fields can be `&mut` arguments, 30,000 random programs: 261,550 runs that ended, 349,706 values of contracts. In runs that returned, 2,474 calls with an element as `&mut` argument, 812 of them one of an array of structs or a field of one. 8,339 runs that returned were in programs with a `permutation` of structs | no difference |
| Native programs against the Lean semantics, 2,500 random programs: 7,297 runs that returned and 14,637 that faulted. 1,500 others since arrays can hold structs: 8,862 and 8,447. 1,500 more since they can hold enums, and their elements can be `&mut` arguments: 8,396 and 8,808 | no difference |
| Lexer and parser in Troth, built natively, against the ones in Rust: 47,114 texts, 9,119 of them without an error, the others with 12 kinds of errors | no difference |
| 28 bugs planted in the lexer and the parser in Troth ([table](research/reviews/frontend/README.md)) | 21 noticed by that comparison, the other 7 by the proof |
| Matching engine, built natively, against a second one that an agent wrote from the description alone: 200 inputs of 1,000 lines, one of 20,000, one in single bytes, and one with `troth serve` | no difference |
| JSON parser, built natively, on [JSONTestSuite](research/reviews/json/README.md): 95 texts that have to be accepted, 188 that have to be refused, and 35 that may be either | as asked. 21 of the 35 are accepted, 13 aren't UTF-8, and one begins with a byte order mark |
| JSON parser, built natively, against Python's `json`: 100,000 random and damaged texts, 40,986 of them accepted | no difference in what is accepted, or in what Python reads from the output |
| The specification of JSON against the rules as they stand in RFC 8259 and RFC 3629: 428,825 texts, 27,131 of them JSON | no difference |
| 71 mistakes planted in the JSON parser and its specification ([table](research/reviews/json/README.md)) | 63 noticed by the proof, 4 by the tests, and 4 by two proofs about the specification alone |
| Programs whose contracts, types or functions changed, against approved contracts, about 60 | refused with the right error, or accepted if the approved contract still follows |
| All 12 examples, the lexer and the parser in Troth, each against all of its own contracts | accepted. 3,134 obligations instead of 2,208 for the matching engine (measured again since it has contracts about text), 13,606 instead of 11,701 for the parser |
| Programs of the repository cut into a file for each item, 200 random programs too, and 315 wrong ones between other files | the same trees, errors and places |
| One file, against the version before there could be several. `check`, `tree`, `core`, `contracts`, `run`, `mutate` and `prove` for 432 programs, 4,744 pairs of runs. These and `--evidence`, `--approved`, `serve` and `build` for 500 programs, most of them damaged, 6,785 pairs, and for 26 others, 104 pairs | the same, except for the usage text |
| 4,007 short command lines, 139 of which worked before | these 139 do the same |
| Search against brute force on small values | proved nothing invalid |
| Rust certificate check against the one in Lean, about 105,000 certificates | they agree, except for one harmless case below |
| Broken, missing, lying or too hungry `trothck`, 20 kinds | never reported as verified |

The random programs run with 1,500 seeds in `cargo test`. The larger numbers are from single longer runs.

**Do the contracts say enough?** `troth mutate` changes one thing at a time in the examples:

| Mutants | Killed by a run | Still meet the contract | Unknown |
|---|---|---|---|
| 318 | 247 | 33 | 38 |

That is without the programs in `examples/loops`. The matching engine has 749: 435 killed by a run, 27 that still meet the contract, and 287 unknown. From reading them, the 27 do the same as the original. Before its contracts said something about text, 203 of 655 still met them, and the test against the second engine noticed 167 of these
([log](research/LOG.md#23-can-a-contract-say-what-a-text-means)). Before samples also came from [runs of the program](research/LOG.md#21-where-do-samples-come-from-that-satisfy-a-special-contract), a run killed only 79 of the 655.

The first milestone had 306, without `orders` and `buffer`. Mutants are now made from the source tree, so statements that the lowering adds, such as
one store for each element of an array literal, are no longer changed. Of the 33, 10 change the test data in the `main`
of `sort`, whose contract is weak on purpose. The rest are mostly
equivalent to the original, such as `<` for `<=` between equal values. "Unknown" is mostly loops that never end.
An example of what this is for: the first contract of `sort` asked only for a sorted result. A sort that
overwrites an element instead of swapping met it. `permutation(result, old(a))` rules that out.

## Reviews

The reviewers were AI agents that wrote none of the code. Nobody independent has reviewed Troth yet.
On 2026-12-31, the owner read the Lean text as it was then (5e9c974) and found nothing wrong. Later changes in `formal/` aren't covered by that.
[A guide](docs/READING_THE_LEAN.md) says what has to be read to compare the theorems with the README. Four AI agents tried it, and
found all six definitions that had been made wrong in three copies, and none in an unchanged one ([trial](research/reviews/reading_guide/README.md)). That is no evidence about people.

**What the owner has decided.** On 2026-12-29 the owner of the project accepted these seven rules, from a summary of them. That
isn't a review of the definitions in Lean:

1. A result outside of its type is a fault, and so is dividing by zero. `%` also faults if the quotient doesn't fit.
2. Contracts use unlimited integers and never fault. An index outside of an array gives 0. Since then, the front end also
   demands that no index in a contract is outside ([decision 13](docs/decisions/0013-indices-in-contracts.md)).
3. An invariant holds whenever the loop is about to evaluate its condition, also the last time.
4. `&mut` arguments are copied in after the other arguments are evaluated, and copied back when the call returns.
5. In `ensures`, a parameter by value means its value on entry.
6. A verified function never faults, and `ensures` holds if it returns.
7. If it also has a measure, it does return.

**The Lean core and `trothck`** (all attacks before commit `57a073e`, and most of them again at `a4c4e78`). No
soundness bug: 540,000 random programs, of which 87,000 were accepted, with 1.65 million runs and no contradiction; 21 programs written to misbehave, with thousands of
hostile certificates each; and the proofs passed `leanchecker` and the independent checker `nanoda`. To see whether
these tests would notice a bug, the reviewer planted 14 in copies of the checker. Random programs found 8, cases written
for the purpose found 5 more, and one (a `fill` that reuses a logical variable) was never found, so for that rule only
the proof counts. What the review did find:

- `audit.sh` accepted a theorem that never reached Lean's kernel, and nothing fixed what the theorems say. Now
  `leanchecker` runs on every module, and `formal/Statements.lean` repeats the statements.
- Core formulas could use an array as an integer, which counts as 0, so a contract could say nothing. `trothck` now
  rejects them. No example or test was affected.
- Three wrong statements in CORE.md, and numbers such as `1_000` in core text. Both are corrected.
- Left as they were: a parameter type without values was accepted, so such a contract said nothing (refused since
  `trothck` reads source trees); `trothck` accepts a
  program without functions; function names may repeat in core text; and `audit.sh` doesn't notice a `Main.lean`
  that always exits with 0, but `cargo test` does (`certificates_belong_to_one_program`).

**The front end and the lowering** (at commit `266af8c`). The reviewer wrote its own generator and evaluators in
Python from LANGUAGE_SPEC.md, so that errors of the parser and the type checker, which our two interpreters share, would
show. On 27,073 random programs with 1.3 million runs, results, faults and the value of every contract clause agreed.
Of 348 hand-written claims, in true and false pairs, no false one was accepted, and 9 true ones weren't proved. Of 17 bugs planted in a copy, 14 were found
at once, one only after the generator was extended, and two showed up only as compile errors or a crash. The review found
no bug in the lowering or the type checker. It did find these, all fixed and with regression tests:

- **A lone carriage return didn't end a comment.** An editor may show an `ensures` clause on its own line where the
  compiler sees only a comment, and the program was reported as verified without it. Such characters are now errors.
- **A `decreases` that nothing checked was dropped silently**, and the function was reported as `partial`. Now it is an error.
- The source could send control codes to the terminal through error messages, and so hide a verdict.
- `--evidence` left the files of an earlier program in place when the new one failed, could name the wrong checker,
  and didn't say when a contract is empty.
- An empty program counted as verified, and `mutate` tested contracts against functions that broke them.

**What changed after these two** (up to commit `5025997`): permutations, the sort check, the number reader, and the fixes
above. No soundness bug: 956,000 random programs, of which 173,000 were accepted, with 2.9 million runs and no
contradiction; 16 false claims about permutations and 40 termination cases, none accepted wrongly. Random certificates
turned out to be a weak test of the permutation lemmas: they didn't notice a broken one either. What counts for those
is the proof in Lean. The review found these, all fixed and with regression tests:

- `audit.sh` could still be passed by a hostile change: a false theorem in a subfolder or the root module, compiled
  code swapped for other code, a redefined `example`, or a replaced binary. It now builds from scratch, covers every
  module, refuses words that metaprogramming needs and compares the binary. `formal/audit_test.sh` plants seven faults.
- `--evidence` could delete a file that `troth` didn't write, and deleted good evidence after a mistyped file name.
- File names could imitate a verdict in messages, and nested quantifiers made sample runs take minutes.

**The proof of the lowering** (at commit `b739789`), and the fixes above. No soundness bug: 14,682 random programs with
705,000 runs and 13 million values of contracts, invariants, `prove`s and measures agreed with an evaluator written
from LANGUAGE_SPEC.md, and no odd or hostile tree got a false contract accepted. The proof scripts themselves weren't read, only
the definitions and statements. It found these:

- **The theorems about source programs say nothing about `prove` and `invariant`.** With a lowering that makes both
  true, every proof still went through. Nothing was wrong, but SOUNDNESS.md hid the gap. `source_claims` closes it, and
  `audit_test.sh` plants both lowerings.
- `cargo test` missed 4 of 21 planted bugs, each of which made a false claim count as proved: fields of a struct
  literal in a rotated order, `let` with three names, three nested quantifiers, and a measure that isn't printed. All
  four are caught now.
- `audit.sh` accepted a `trothck` that accepts everything, through `import  Lean` with two spaces and an `#eval`. It
  now allows only our own imports and no commands with `#`.
- `--evidence` deleted a manifest that somebody had edited, and put the folder's name into messages unfiltered.
- An array literal with 1,000 elements took more than 10 GB. The limit is 200 now.

The reviewer also proved that more fuel never changes an outcome, and that proof is now `Troth/Fuel.lean`. Its author
wasn't the author of the rest. The fixes themselves have been tested, but nobody except their author has reviewed them.

**The foundations** ([report](research/reviews/FOUNDATIONS_AUDIT.md), at `558b6c4`, and of `source_claims` at `285153f`).
Definitions and statements, not proof scripts. No soundness bug. What was between the theorems and the word "verified",
all fixed here unless it says otherwise:

- No theorem covered `prove` and invariants, and a front end that replaced every `prove` by `prove true` passed the
  differential test. There is a theorem now, and a test for the front end (`tests/claims.rs`).
- The first version of that theorem didn't imply `ensures` of inner calls, although SOUNDNESS.md said so. It does now.
- A callee that never returns makes everything after it provable. That is what partial correctness means, but the output
  didn't say that no sample had finished.
- Code after a `return` was dropped silently, with its `prove`s. It is an error now.
- The warning for a `requires` that nothing satisfies misses cases. It also looks at the samples now.
- Open: an obligation that follows from a `prove` that failed counts as accepted in the numbers and in `--json`, though
  the program is still not verified. The axioms in the evidence manifest are a constant in `troth`, not the result of an audit
  of the checker in use. A wrong value for a loop measure in the source isn't covered by a theorem, only termination is.

**Enums and `match`** ([scripts](research/reviews/enums/README.md), at `558b6c4`). No soundness bug: an evaluator written from
LANGUAGE_SPEC.md agreed on about 70,000 runs, and no false claim was proved. But of 40 planted bugs the tests missed 26, among
them several that would let a false contract pass if they were real. All 40 are caught now. The review also found
that `source_run` didn't say that results have their type, which for enums left out what is in the unused half of a value. It does now.

**Joined branches** ([decision 8](docs/decisions/0008-branches-join.md), [scripts](research/reviews/joins/README.md), at `558b6c4`).
No soundness bug: of 7,718 false claims in random functions none was accepted. But the change had lost proofs, which nobody had
noticed: squares and products after a single `if`, and a `match` with 13 arms. Decision 8 had the costs wrong too. All the lost programs
that the review found are proved again, by leaving out what nothing reads any more and by a better search
([log](research/LOG.md), entries 5 and 6).

**`&mut` parameters** ([decision 12](docs/decisions/0012-mutable-parameters.md),
[review](research/reviews/mut/README.md) at `b9f1caf`). No soundness bug: a second evaluator, written from LANGUAGE_SPEC.md, agreed on 55,568
runs with 68,589 values written back, and none of 3,428 false claims was proved. Of 29 bugs that the reviewer planted, the tests missed 6.
One of them would have mattered: with `&mut x` taking an outer `x` of the same type, a false claim was reported as verified, because
both of our evaluators use the names that the type checker resolved. All are caught now. The review also saw a test hang, because
a process that watches `trothck` could inherit its pipes. That is fixed, but it couldn't be repeated on purpose.
The author had planted 19 more, one at a time. The 9 in Lean, such as final values that are lost or
swapped at a `return`, or an `old` that is the final value, each stopped the proofs from building. The 10 in the front end and
the interpreter each failed a test. Places that overlap are refused twice: with `mut-overlap`, and by `trothck` if the front
end lets them through. That passing by reference does the same as copying is tested, not proved.

**The fixes of these reviews** ([review](research/reviews/fixes/README.md) at `8bedcd4`), without `&mut`. No soundness bug: none of
2,389 false claims was proved, and definitions and statements say what the documents say. Of 48 planted bugs the tests missed at
least 15. Four are still missed, which can only lose proofs or time. What was wrong:

- The better search had lost proofs again: `gcd` in the benchmark programs, which no test ran, and rows of more than 13 `if`s
  before a product, because it took a case for every path. Both are back, with tests.
- `unreachable-code` missed code after a value that always returns, such as `let x = if c { return 1; } else { return 2; };`. A
  `prove 1 == 2` after it was "verified, 0 of 0 obligations". It is an error now. Dead code inside a single statement still isn't reported.
- `formal/audit_test.sh` failed on this commit, because it planted its weaker theorem in a statement that had changed.
- One fix of the reviewer lost a proof, the inline `isqrt`, which the author's test noticed when both were merged.

**All of it together** ([review](research/reviews/merged/README.md) at `4bd816c`, the merge of joins, enums and `&mut`, with what changed
afterwards). No soundness bug. In Lean, the merged `source_run` implies the version of either side. The same functions with
`&mut` parameters and with values and tuples have the same 62,076 of 63,901 obligations proved. What was wrong:

- Measuring the memory of `trothck` could wait for another process to end, and until then nothing enforced the limits. Fixed.
- Files of a `troth` that was killed could make a later one fail. Fixed.
- Open: n `if`s inside one term of a specification give 2^n obligations ([limitations](KNOWN_LIMITATIONS.md)). This is what fills the
  memory for a few random programs. Reading obligations one at a time takes a third of the memory, which isn't a cure.
- Open: against the search before the merge, 151 of 24,346 obligations with `*`, `/` and `%` are proved in addition, and 13 no longer.
  Giving up on products takes up to 8 times as long.
- Open: `troth` can leave `trothck` running if it is killed in the moment after it started it.

**Elements of arrays as `&mut` arguments** ([decision 14](docs/decisions/0014-elements-as-mutable-arguments.md),
[review](research/reviews/elements/README.md) at `fe32ca5`). No soundness bug: a second evaluator, written from LANGUAGE_SPEC.md, agreed on
275,120 runs that called 32,779 functions with an element, and none of 4,315 false claims about such calls was proved. `trothck` alone refused all of 31
wrong trees. The review planted no bugs. The author planted 41, of which the tests and proofs missed six at first. One of them would have mattered,
as for `&mut` parameters before: with `&mut a[i]` taking an outer `a` of the same type, a false claim could pass. All are caught now. What the review found:

- Messages couldn't tell two indices apart that aren't variables. They say `index(g(i)) != index(g(j))` now.
- A fault inside an index was reported at the whole call. It has the position of the index now.
- Open: several calls with 32 elements in one function take memory with the square of their number, and calls with an element and many arguments by value make
  sample runs slow ([limitations](KNOWN_LIMITATIONS.md)).

The fixes have been tested, also with the scripts of the review on 3,000 new programs, but only their author has looked at them. Still so: in `--json`, the `id` of
a `mut-overlap` starts with `assert-`.

**Native code** ([decision 15](docs/decisions/0015-native-code-through-rust.md), [review](research/reviews/native/README.md) at `700f777`). No
wrong result, no wrong fault, and nothing was built without an accepted proof: 5,004 random programs with 29,215 calls agreed with `trothck run` or with
an evaluator written from `Semantics.lean`, each also under nine small memory limits. `troth prove` does exactly what it did before. What was wrong, and is fixed with tests:

- Printing a result took up to 5.7 times the memory limit, because nothing counted it. It takes none now.
- `troth build a.troth @args` made `rustc` read its options from a file, and could overwrite a source file. `rustc` never sees the name of the program now.
- `a = f(a)` in a loop copied the array each time, although decision 15 said otherwise.
- Results nested more than 64 levels deep couldn't be built, and programs named folders of the computer that built them.
- Open: functions with many arrays take long to build ([limitations](KNOWN_LIMITATIONS.md)).

After the fixes, the scripts of the review found no difference in 1,051 new programs with 5,903 calls. The fixes themselves have been reviewed by nobody but their author.
The author planted 42 bugs in all, and the tests notice each of them. They missed eight at first.

**How native code stores arrays** changed three times after that review ([second review](research/reviews/arrays/README.md) at `dc81c42`, `c961e17` and `9cabe4f`). No result was ever wrong, in 9,752 random programs of the
reviewer. What was wrong is time and memory:

- First each array got one owner. Usual ways to write a call then copied whole arrays, and a verified parser ran out of memory. Now arrays that are copied somewhere are shared until one of
  the owners changes them, and the others still have one owner.
- Arrays that a function only looks at stayed until it returned, so recursion could keep one for each level, 1.6 GB in one program instead of 5 MB. Now each array is dropped right after its last use.
- With the first version of that, `rustc` took 132 s for a function with 100 arrays and 200 returns. It takes 2 s now, as before.
- Open: one copy anywhere makes an array up to ten times slower than without, as slow as it was before all this ([decision 15](docs/decisions/0015-native-code-through-rust.md)), and some arrays still stay for
  too long ([limitations](KNOWN_LIMITATIONS.md)).

The author compared the final version with both older ones on 1,746 new random programs with 8,949 calls: the same results, never more bytes in all, and in 6 calls up to 9 bytes more at once. The author also planted 65
bugs in all, which the tests notice. Only the author has looked at the last fix.

**Notes about copies** ([design](docs/design/MOVES.md#step-1-notes), [review](research/reviews/copies/README.md), on 2026-12-31). `troth build` says where a program copies an array, and why. The compiler also makes fewer copies of its own: it assigns an array to another variable as late as possible ([sink.rs](crates/troth/src/sink.rs)).
A mistake there would give wrong results without a word from `rustc`, so this is what was tested:

- A reviewer who wrote none of it ran 6.7 million small functions in core before and after that pass, by an evaluator written from `Semantics.lean`, and 2,013 random programs natively and in Lean: no wrong result. But the reason in a note was wrong in 1 of 100 cases, there were notes about variables that only branches read, and the tests missed two mistakes in the pass that would
  change results. All three are fixed, the second one by a change of the pass that the reviewer proposed. The author ran the check of all small functions on it again, and 611 other random programs natively and in Lean, without a difference. Of 2,588 reasons, 5 are still false. Nobody else has read the final version. The other numbers here are from before that change.
- 1,749 of 1,998 random programs are printed differently since then, and none of these copies in more places. The reviewer found others that do, 11 of 2,313, although no run copies more. 1,500 other random programs give the same as the Lean semantics, in 8,322 runs that returned and 8,760 that faulted. 600 random core programs give the same as the evaluator in Python from the first review, in 4,272 runs.
- Compared with the version before, the results are the same in these 4,272 runs, and in 1,500 runs of 500 other small programs. No call counts more bytes in all. One counts one byte more at once, because a parameter that nothing assigns to any more is borrowed, and its caller keeps the array. The reviewer built a program where that is a whole array, so it can need twice the memory.
- Of the 20 programs in this repository that can be built, two have a note, and both are right. In the random programs, the number of copies in the Rust text is the number of recorded ones.
- The author planted 29 mistakes in it. The tests missed two at first, and there was no test for a third. They notice all of them now, and still the older ones about moved and shared arrays. After the change that the reviewer proposed, two of those got through until there were new cases for them.
- The programs in `benchmarks/native` and the engine are as fast as before. A sort that looks at its array in `same(a, first(a))` at the end takes 0.07 s instead of 0.69 s.

**Programs that run in a loop** ([decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md), [review](research/reviews/serve/README.md) at `9b029d2`). No `step` ran without
a proof or with a false `requires`, and `troth serve` and native programs never differed, in 662 random programs with 13,734 calls. What was wrong, and is fixed:

- Input or output that can't be used was lost, with exit code 0. It ends with 2 now, except for what was closed before the program started ([limitations](KNOWN_LIMITATIONS.md)).
- `serve_sound` said less than its comment: a loop that refuses every call would satisfy it. The reviewer proved what `serve` does exactly, and also that the two functions that `troth build`
  adds are enough. Both are part of the proofs now. The author of the first theorems has read them.
- The tests missed five mistakes that the reviewer planted, such as a `requires` of `start` that nobody looks at. They notice all 31 planted bugs now.
- An idle `troth serve` used 24 % of a processor. It uses 7 % now. This was measured, and no test looks at it.

Nobody but the author has read these fixes, apart from the theorems. Since the arrays changed again, 149 more random programs with 3,237 calls showed no difference.

**Native code without proofs, the search and obligations in a file** ([review](research/reviews/search/README.md) at `a8de8b0`). No wrong result in 2,797 random programs, no certificate that `trothck` refused, and nothing counted
as verified that wasn't. What was wrong: a program that verified before didn't any more, and the work of the search wasn't bounded by its steps. Both are fixed. Open: leaving out what only proofs need can make a
deep recursion run out of memory ([limitations](KNOWN_LIMITATIONS.md)).

**Constants, the parser in Troth and the search once more** ([review](research/reviews/parser/README.md) at `2ef90b8`). The reviewer wrote 641 texts from LANGUAGE_SPEC.md before opening a parser. The two parsers agree on them and on
10,574 random and changed ones, except for the number in `a.18446744073709551616`, which no program can use. No finding about constants. What was wrong:

- The contract of the parser in Troth was weaker than the words about it: five wrong versions of the parser verified. All five still do, but the wrong trees of three of them don't fit the contract any more, so these parsers end with error 9 instead. A missing comma after an arm of a `match` is ruled out too. The other two are a parser that adds nodes
  that belong to nothing, and one that refuses every text. The contract still allows both, and the documents say so.
- LANGUAGE_SPEC.md didn't say that a statement which starts with `if` or `match` ends with it, and five smaller things. It does now.
- The search tried every subset of the facts that look like the goal, which took seconds for 16 of them. Now it takes milliseconds.
- Open: of 2,400 odd random claims, `2ef90b8` lost 13 that the search proved a few commits earlier, with 3 % of the usual limit on steps. After the fixes, 6 of the first 1,200 are lost, and four of these with the usual limit too. No natural claim is among them.

Nobody but the author has read these fixes. The reviewer's own list of all trees for 2,131 texts agrees with the new contract, except for struct literals in conditions, which it leaves open.

**The matching engine** ([review](research/reviews/matching/README.md) at `661bc34`). No wrong behaviour, in 7 million lines with all short sequences of orders and 960,000 lines with all short texts, against a second engine. The reviewer
proved that the contracts of `order` and `cancel` allow only one result. But nothing was proved about the function that called them: ten wrong versions of it verified, while the documents spoke about the whole program. That function has the whole
contract now, and eight of the ten don't verify any more. The other two write something wrong. The loop around it is still not proved: a version that empties the book after each line verifies. The test notices all of these. The author made these changes, and nobody else has read them.

**The definitions and statements once more** (`Source.lean` and `Statements.lean` at `f9aceb7`), by another AI agent, which compared
them with the documents and with about 45 small cases. No error in a definition or a theorem. Four comments and one sentence
were wrong, and are corrected: `a % 0` is `a` and not 0 in specifications, audited runs do evaluate invariants and `prove`, one example of
an audit never returns, some terms are defined in other files than the header said, and `verified_claims` says less than
`source_claims`. That report isn't in the repository.

**No index out of bounds in contracts** ([review](research/reviews/indices/README.md) at `9fbff58`). An index outside of an array is 0 in a
contract, and a contract that depends on it was accepted, such as `a[result] == 0` for a function that returns `a.len()`. No false claim was proved,
but it isn't what a reader expects. Now the front end adds the condition that there is no such index. The reviewer compared it with an evaluator of
their own on 1.3 million runs and 9,184 functions and found no index that gets through. What was wrong:

- An index used thousands of times filled the memory, because every use had a condition of its own. Fixed for the same use again, with a
  test. Open for thousands of different ones, such as `a[i]`, `a[i + 1]` and so on from nested spec functions ([limitations](KNOWN_LIMITATIONS.md)).
- Long chains of `&&` and expressions without an index counted too much against the limits. Fixed. Some long chains are still
  [too much for the search](KNOWN_LIMITATIONS.md).
- The note about indices came with goals that have nothing to do with one, and `troth mutate` pointed to `requires` instead of the body. Fixed.

The author made these fixes, and nobody else has read them. The evaluator of the reviewer still agrees, on 775,000 other runs and 3,332 other functions.
Of 34 bugs planted in the final version, the regression test noticed 32, and all since two cases were added.

**Arrays of structs** ([review](research/reviews/arrays_of_structs/README.md), on 2026-12-30). No false contract verifies, and a second evaluator, written from LANGUAGE_SPEC.md, agreed with both interpreters on 38,300 calls of 3,050 random programs. But a new array of structs in a branch, in an arm of a `match`
or in a loop made a function unprovable, because `trothck` added a claim about a variable that doesn't exist on the other way. That is fixed, and so are two wrong estimates of sizes and five errors in documents and messages. Nobody but the author has read the fixes. The scripts of the reviewer ran on them
again: no difference in 6,320 other calls, and none of 1,299 false claims verifies. Of 33 mistakes that the author planted, 13 broke the proof, and tests noticed the others, three of them only after a test was added.

**Enums in arrays, elements as `&mut` arguments, and `permutation` of structs** ([review](research/reviews/arrays_of_structs/README.md#steps-2-and-3), on 2026-12-30). This changed core and four rules of the checker, with their proof ([decision 18](docs/decisions/0018-core-compares-tables.md)). Another reviewer than for the first part
found no false contract that verifies, among 1,908 random false claims and about 500 other programs, and no difference in about 44,600 calls of 3,541 random programs. What was wrong:

- Open: after `swap(&mut a[i], &mut a[j])`, `permutation(a, old(a))` isn't found for elements with most enums. In place it is ([limitations](KNOWN_LIMITATIONS.md)). With 15 or more fields it wasn't either, and now it is with up to 60.
- Open: the limits for arguments and literals count elements and not their fields, so a short program can need too much memory. `trothck` is stopped then.
- Messages about arrays of enums had goals that nobody could have written, and once another code than the documents say. Fixed. LANGUAGE_SPEC.md and SOURCE.md had wrong sentences, one of them about the type of a literal such as `[(1, 2), (3, x)]`. Corrected.

Nobody but the author has read these fixes. Of 60 mistakes that the author planted, half of them for this part, 26 broke the proof, three the examples in `Statements.lean`, and tests notice the others. Some got through until a test was added: three in the first part, five in this one.

**Permutations by an array of positions** ([review](research/reviews/permutations/README.md), on 2026-12-31). One more rule in the checker, with its proof ([decision 20](docs/decisions/0020-permutations-by-positions.md)), so that a merge can be proved to lose nothing. A reviewer who wrote none of it found no certificate that proves something false: among 2,568 changed ones,
and in 183,052 runs of 1,512 random programs that verify. The statement of the rule in `trothck`, its copy in Rust and CORE.md are the same for 4,000 random tables. All programs that existed have the same trees, core programs and obligations, and take as long. What was wrong:

- The last step of a shift wasn't found for elements with several fields, although the guide said so. Fixed, for up to 12 fields.
- Open: two steps by positions need a `prove` in between, and a wrong claim about arrays with many writes can take 20 seconds.
- Three sentences in documents promised too much or too little. Corrected.

A second reader has looked at the fixes since (below). Of 26 mistakes that the author planted, nine broke the proof, and tests notice the others, one of them only after a test was changed. The reviewer planted 15 more. What gets through there can only lose proofs or time, or is in a test.

The prototype of the first part had a soundness bug: `(a[i], b[i]).0` lost the bounds check of `b[i]`. It was in a branch and never in a version of Troth. `tests/run/arrays_of_structs.troth` has the program (`dropped`).

**The fixes to the check of indices** ([review](research/reviews/index_fixes/README.md), on 2026-12-31). The two commits that answered the review above had been read by nobody but their author. No contract is accepted that can need an index outside of an array, in 1.2 million runs of 1,840 random programs
and in 3,360 random functions, and no right one is refused because of them. Six smaller problems, four of them about messages, and those are fixed: a note about indices was missing or came too often, `troth mutate` pointed into another function, and `troth run` blamed the body when
`requires` used up the budget. Still open: a contract that uses two indices in turns can fill the memory, and expressions without an index can count twice against the limit for sizes. The [limitations](KNOWN_LIMITATIONS.md) said otherwise about the first, and are corrected. A second reader has looked at the fixes since (below).

**Cases that are left out, and shorter obligations** ([review](research/reviews/cases/README.md), on 2026-12-31). This changed the lowering and its proof, and how `troth` reads what `trothck` prints. No wrong contract is accepted, nothing that verified before is lost, and no obligation is gone whose case can happen: 511 random programs
with 102,200 calls, 435 random functions, and 17,910 obligations compared as text. What was wrong is small: sentences in the documents that promised more than is true, a broken checker in a test that broke for another reason than its name says, no test for the names of obligations, and messages that show the wrong line of
nonsense from `trothck`, or a panic. All of that is fixed. A second reader has looked at the fixes since (below). Still so: a `trothck` that prints a million nested `not`s crashes `troth`.

**Approved contracts** ([decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md), [review](research/reviews/approved/README.md), on 2026-12-31). A reviewer who wrote none of it found no wrong contract that is accepted, among 95,100 random pairs of an old and a new program. An evaluator of their own judged them, except for about 4,000 where no sample said anything or the new program wasn't proved. An agent without the source tried 232 times to pass three contracts that can't be met, and didn't.
The reviewer planted 12 mistakes, and the tests missed five. With two of these, `troth` would have ended with 0 when it must not. The tests notice all of them now, and four sentences are corrected. Nobody but the author has read these fixes. `trothck` proves that the approved contracts still hold. That no function is gone, that no type changed, and which functions have to
return is checked by the front end, which is tested and not proved. Of 49 mistakes that the author planted, tests notice 47, one of them only after a case was added. The other two only do more work and change no result.

**The text of the matching engine** ([review](research/reviews/text/README.md), on 2026-12-31). The contract of `write` allows one text only. No wrong behaviour in 14,809 lines against a second version of the rules. But the proof about reading said nothing about lines with a number above 2^63 - 1, although the documents said "exactly", and the reviewer wrote an
engine that takes such a line for an order and passed it. That wasn't a soundness bug: the proof asked for an array that doesn't exist for such a line. It is closed for all lines of up to 10^9 bytes, and that engine is refused. The proof about writing covers all answers now, and not only those to new orders. A second reader has looked at the fixes since (below).

**The fixes after these reviews** (a second reader, on 2026-12-31, who wrote none of them): the ones about indices, cases, the engine's text, permutations, and how the parser counts levels. No wrong verdict, and nothing counted too low, in 4,000 random outputs of a broken `trothck`, 2,100 random expressions and 2,400 random obligations. What was wrong, and is fixed:

- `troth` crashed on a label that doesn't exist, and could blame the wrong function or line, if `vcgen` lies. Now it compares what `vcgen` and `check` say that each obligation is about.
- `TROTH_SECONDS` didn't hold for a `trothck` that closes its output and goes on.
- The search lost a proof about a struct: four facts about single fields kept it from the one about all fields.
- Nothing proved that an empty line gives no answer in the engine. The parser still added up the levels of the two bounds of a quantifier.

Still so: 20,000 nested `not`s from a broken `trothck` crash `troth`, and a million short lines can keep it busy for very long. Nobody but the author has read these last fixes.

**Programs in several files** ([decision 21](docs/decisions/0021-several-files-are-one-program.md), [review](research/reviews/several_files/README.md), on 2026-12-31). A reviewer who wrote none of it found one command that said "verified" for a wrong contract: `troth prove --evidence` read each file twice, a pipe is empty the second time, and so the
proof was about the other files. It is fixed, and `tests/files.rs` has a test that failed before. No version on `main` had it. Nothing else changed a verdict: every command says the same for several files as for their text in one, in 2,029 pairs of runs, and for one file as before, in 9,693. Smaller problems were a name printed with its control
characters, four gaps in the tests, and sentences that promised too much. These are fixed. Others are only written down in the decision or the review: one file whose name has a ` + ` in it looks like two in some messages, two names in the list can look the same, a link to `/dev/stdin` is listed and read as empty, `troth build a.troth .troth` overwrites
a file with that name, as it always has, and in `troth run a.troth id 5//b.troth` the last argument is still the number 5. The tests notice all of 39 planted mistakes, seven of which are from this review. Since then, an agent that had written none of it has read the whole change to `crates/troth/src` as it is now, and repeated the first finding on it. It found nothing wrong.

**The JSON parser** ([design](docs/design/JSON.md), [reviews](research/reviews/json/README.md), on 2026-12-31). One reviewer attacked the contract before there was a program, and another one the finished program. Neither found a text that is judged or written wrongly, or a difference between the specification and the RFCs. Both found that the claims said less than they
seemed to. The first design allowed a program that refuses everything, one that begins with a bracket nobody sent, and one that forgets a piece. The finished one still allowed a program that refuses everything, without a change in any line that the design told a reader to read, because the claims took the contract of `step` for granted. Now they
go through the whole input, from `start` on, and that program is refused. That wasn't a soundness bug: `trothck` proved what the contracts say. It shows how easily a contract can be about less than its author thinks. Counts and sentences that were wrong are corrected.
A third reviewer attacked them as they are now, and no wrong answer got past them. It could still change the specification together with the program without a test that fails, and that is closed. What was changed after that is comments, documents and tests, and the agent that ordered the work has read it.

Each reviewer also fixed some of what they found, except for the last thirteen reviews. Only the author of the rest has read those fixes. All have tests, except that
obligations are read one at a time. What the author changed after the review of all of it together, a message, comments and documents, nobody else has read.

**Certificates that are kept between runs** ([decision 22](docs/decisions/0022-certificates-are-kept-and-checked-again.md), [review](research/reviews/cache/README.md), on 2027-01-01). A reviewer who wrote none of it found no way to have a wrong program accepted, in 1,639 runs with changed files, and no difference without `TROTH_CACHE` in 2,043 comparisons. It checked the fixes as well.
About one certificate in 1,200 was never found again, and a file next to the cache could be overwritten, also through a link. Both are fixed, and so are most of the other things that could be lost. A file that somebody made on purpose can still use up the memory, so that `troth` ends with exit code 2 for a right program. 14 of 28 planted mistakes got past the tests. The tests now notice all but one of 38, which only costs memory.

## Known bugs and gaps

- The Rust copy of the certificate check rejects a few certificates that Lean accepts, for products above the size
  limit. This can lose a proof, not make a false one.
- See [KNOWN_LIMITATIONS.md](KNOWN_LIMITATIONS.md) for what is missing on purpose.

## Soundness bugs so far

None in the Lean checker. One in the front end: the carriage return above, where the program that was verified
wasn't the one that a reader could see. Tests: `tests/negative/control_*.troth`. Another one was only on a branch: with `--evidence` and a pipe among
[several files](#reviews), the proof was about the other files. Test: `a_file_is_read_once` in `tests/files.rs`.
