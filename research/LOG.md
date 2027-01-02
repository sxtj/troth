# Research and engineering log

One entry per question. Newest last. Numbers are from one Apple M3 Pro with 18 GB, macOS, debug build of `troth`, unless an
entry says otherwise. "Commit" is where the change or the measurement can be repeated.

## 1. Can a run still take the computer down?

- **Question.** After the crash on 2026-12-28, can a heavy run outlive its supervisor or pass its limit?
- **Hypothesis.** The first `limit.py` was enough.
- **Method.** Kill `limit.py` and `troth` with SIGTERM, SIGINT, SIGHUP and SIGKILL while a child allocates memory or
  sleeps. Compare the resident size with the footprint of a process whose pages the system compresses.
- **Result.** The hypothesis was wrong, twice. A killed `limit.py` left its job running, and so did a killed `troth` with
  `trothck`. The resident size leaves out compressed pages. Both are fixed ([decision 10](../docs/decisions/0010-resources-are-limited.md)).
- **Limits.** Memory is sampled, so a process can pass its limit for a moment.
- **Repeat.** `python3 tools/limit_test.py`; `cargo test -p troth --test checker`. Commit `3f8a674`.

## 2. Why does `cargo test` take 45 seconds?

- **Hypothesis.** The unoptimised prover is the bottleneck, so optimise that crate in the `dev` profile.
- **Result.** Negative: 33 seconds, because the time is in a few long single-threaded tests. Dropped. Splitting two of them
  by seed and running all test programs side by side takes 22 seconds, with the same cases.
- **Repeat.** `python3 tools/limit.py --seconds 600 6 python3 tools/test.py`. Commit `3f8a674`.

## 3. Why did an array literal of 200 elements take 12 seconds and 500 MB?

- **Hypothesis.** The search is slow on long chains of stores.
- **Method.** Size of the obligation text and time of each phase for literals of 25 to 200 elements.
- **Result.** The hypothesis was wrong. The generator was the cause: the bounds check of each store named the array after
  all earlier stores, so the text grew with the cube of the number of elements. A store doesn't change a length, so the
  check now names the array before them. Proved, and core's meaning is unchanged.

  | Elements | Before | After |
  |---|---|---|
  | 50 | 0.12 s | 0.04 s |
  | 100 | 1.17 s, 3.1 MB of obligations | 0.09 s, 0.29 MB |
  | 200 | 12 s, 500 MB of memory | 0.30 s, 50 MB of memory |

- **What it doesn't solve.** A contract about all elements still needs a case per store with a term as long as the chain:
  100 elements went from 3.4 to 2.4 seconds only. Naming the array after each store might help. Not tried.
- **Repeat.** `cargo test -p troth --test proofs obligations_of_stores`. Commit `22f6a16`.

## 4. Can the theorems say what `prove` and `invariant` mean in the source?

- **Hypothesis.** Yes, without a change to core, because the safety argument already carries every contract.
- **Result.** Confirmed: `source_claims`, [decision 11](../docs/decisions/0011-audited-runs.md). The missing piece was
  that the entry values of parameters survive in core.
- **Check against an empty theorem.** `Statements.lean` has five programs whose audited runs find a false contract, and
  `audit_test.sh` plants two lowerings that drop contracts. Both used to pass every proof.
- **Attack by a reviewer** who proposed a statement of their own before seeing this one
  ([report](reviews/FOUNDATIONS_AUDIT.md), section 5): of ten wrong lowerings, the first version refuted those that lose
  `prove`, invariants, `old` or `requires`. It didn't imply `ensures` of inner calls; the second version judges it. Still
  invisible: loop measures, and code that no run reaches.
- **Repeat.** `formal/audit.sh`, `formal/audit_test.sh`. Branch `claims`.

## 5. Did joining branches lose any proofs?

- **Hypothesis.** Only the two kinds that decision 8 named.
- **Method.** A reviewer kept the old generator and compared the two on 16,168 random functions whose claims are known to be
  true or false ([report](reviews/joins/README.md)). `fuzz.py` reduces what one of them loses.
- **Result.** The hypothesis was wrong. No false claim was accepted, but `let mut y = x; if b { y = 1; } y * y` didn't
  verify any more, nor did a state machine with 13 states. Three causes, none of them in the generator's logic:
  1. The search skips an implication if its model satisfies it. The model says nothing about products, so the
     equation of a factor was never used. It now takes in what follows from a known condition, and splits on conditions
     of facts about factors.
  2. It didn't see that `not (not p)` is `p`, and split on such a condition again and again until it gave up.
  3. After a join the hypotheses spoke about every variable that the branches had left different, mostly temporaries that
     nothing reads. Leaving them out needed one new line in the proof, because the join is sound for any choice.
- **Also added:** a lemma for equal factors, `(mulcong a b c)`. Without it, an equation about a factor needs two inequalities and
  a case for the sign. One obligation went from 0.22 to 0.01 seconds.
- **Effect.** Search time in milliseconds, one thread, release build:

  | Shape | n | Before branches joined | Joined, as reviewed | Now |
  |---|---|---|---|---|
  | `match` whose arms assign the enum | 12 | 4 | 82 | 14 |
  | the same | 24 | 15 | not proved | 45 |
  | `match` with an `if` in each arm | 48 | 7 | 280 | 12 |
  | `match` with arrays as payload | 24 | 12 | 1,474 | 53 |
  | `if`s nested, code after each | 32 | not measured | 787 | 788 |

- **Then compared again**, with 946 functions of known truth from new seeds: 431 of 450 true ones are proved now, 428 by the
  version that was reviewed, 424 before branches joined, and every one that an older version proves is proved now. None of the 496 false ones is.
- **What it doesn't solve.** Nested `if`s with code after each still grow with the cube of the depth.
- **Repeat.** `cargo test -p troth --test proofs joins`; `research/reviews/joins/measure.rs` and `fuzz.py` (seeds 101 and 102).
  Branch `joins-fixes`.

## 6. Why isn't the square of a midpoint proved to fit?

- **Question.** `let mid = lo + (hi - lo) / 2; mid * mid` with `hi <= 65536` failed with "a number was too large for the
  search". Found by writing an integer square root as a benchmark.
- **Hypothesis.** The numbers in the linear solver are too large for 128 bits.
- **Result.** Partly. There were four causes, and fixing any one alone changed nothing:
  1. Lemmas about a product used only bounds that are facts. `lo <= 65535` follows from two facts together. The solver's own
     proof that `lo >= 2^62` is impossible gives such a bound: its multipliers say below what `lo` must be.
  2. What is known about a quotient wasn't stated if the model satisfied it by chance.
  3. Facts such as `x <= 2^64 - 1` were multiplied by a variable, which is useless and makes numbers of 128 bits.
  4. Adding two fractions multiplied their denominators, also if they were equal.
- **Cost.** The test with 4,000 random products takes 10 seconds instead of 7, because failing searches look for bounds first.
  They are looked for again only when a condition or a certain fact is new; without that it took 31.
- **What it broke.** All tests passed and the random comparison found nothing lost, but the benchmarks did: one obligation in
  `benchmarks/programs/integers.troth` wasn't proved any more. Looking for bounds gives the solver facts that send it elsewhere. So
  the search now runs without this first, and with it only if that fails and there are products. The benchmark
  programs are part of `cargo test` since.
- **Repeat.** `cargo test -p troth --test proofs bounds_of_factors`. Branch `joins-fixes`.

## 7. Why do some programs take long although search and checker are fast?

- **Question.** `troth prove` took 6.3 s for a chain of 256 functions that call each other, and 24 s for one random program of
  4.6 kB (`oracle.py show-proof 441`), while search and checker took well under a second.
- **Method.** A script in place of `trothck` that writes down how long each call takes.
- **Result.** `trothck run`, the 300 sample runs per function, took 6.2 of 6.3 s and 10.8 of 12.1 s. The random program's
  only function has no parameters, so all 300 runs were the same. A function without parameters now runs once: 12.1 → 1.3 s.
  (The 24 s came from a busy computer.)
- **Not solved.** The chain: 300 runs of 256 functions, each up to 256 calls deep, are 10 million calls. Fewer samples would help,
  but would also find fewer counterexamples in ordinary programs, which don't look like this.
- **Repeat.** `python3 tools/scaling.py gen DIR calls:256`, and `time troth prove` on it. Branch `joins-fixes`.

## 8. Why does the search give up?

- **Question.** Eight `if`s that each change an array element verified before branches joined, and not since. Is the proof out of
  reach, or only the step limit?
- **Result.** Only the limit. With 50 times the steps, all six programs that had given up verify, in 0.9 to 6.5 s and under
  200 MB. Before branches joined, 1,022 small obligations each had the whole limit; now one obligation has it.
- **Decision.** 100 million steps in place of 20 (about 3 s of work). Failing programs hardly notice: 46 programs, 30 of them with
  a false claim, took 5.5 s together in place of 4.2, because most searches end by having nothing left to try. That doesn't
  hold for goals with products, where both attempts can use up all their steps: a later review measured 7.2 s in place of 0.9.
- **Not solved.** Time still grows by 2.5 for each such `if`.
- **Repeat.** `python3 tools/scaling.py gen DIR limit-each:8,9,10 ifs:96 matches:96 largest:24`. Branch `next`.

## 9. How often may the search improve the bound of a factor?

- **Question.** Two factors can improve each other's bounds by 1 for ever. The review of the fixes allowed two improvements for each
  side of a factor on a path, and saw nothing lost by it.
- **Result.** Merged with entry 6, two lose the inline `isqrt`. It fails with 12 and works with 16: each halving of the range takes
  one more. With 16 and without any limit, the same of 947 random claims are proved, in the same time.
- **Decision.** 64, because `LARGE` can be halved 62 times.
- **Also measured.** Whether conditions of factors are looked at early or late makes no difference now, since rows of `if`s before a
  product are proved by the first attempt, which doesn't look at factors: 44 of them in 0.5 s. Without that attempt the late variant
  gave up from 36 on. Late was kept.
- **Repeat.** `cargo test -p troth --test proofs bounds_of_factors`, `research/reviews/fixes/rows.py`. Branch `next`.

## 10. What does it cost to demand that no index in a contract is out of bounds?

- **Question.** An index out of bounds is 0 in a contract, so `ensures { a[result] == 0 }` held for a function that returns
  `a.len()`. If every index has to be inside, does the search still prove the programs that we have?
- **Hypothesis.** Some proofs are lost, because every quantified fact gets a second part. Better searches had lost proofs before.
- **Result.** Wrong. All 16 examples and benchmark programs verify without a change to a contract, and so do the scaling
  programs that did before. The numbers are in BENCHMARKS.md, E.
- **Do the tests notice mistakes in it?** Of 24 planted bugs, one was missed at first by everything, an index below a unary minus. The
  random comparison with the interpreter finds 17 of them, and the one of claims of proved functions almost none, because
  few random functions with an invariant or a `prove` are proved. After the review, 34 were planted in the changed code. The regression test
  noticed 32, and all since it has cases for `&&` after `||` and for two calls of the same spec function.
- **What the measurements missed.** None of our programs uses an index often, so the memory that one index used 4096 times takes was
  found only by the reviewer, who asked how the conditions grow.
- **Were proofs lost?** In 3,332 random functions, four that the version before proves are refused, and no random input shows why. By hand or
  with more inputs, each has an input with an index outside.
- **Repeat.** `cargo test -p troth --test proofs indices`, `research/reviews/indices/oracle.py` with seeds 5000 to 5700 and 6000 to 6700.
  Branch `index-check`.

## 11. Do tests notice mistakes in the printer of native code?

- **Question.** Nothing about native code is proved, so what the tests notice is all there is. Do 400 random programs, the runs with known
  results and a few cases by hand notice typical mistakes?
- **Result.** Not at first. Of 37 planted bugs eight were missed, and three only made a test run for minutes. Random programs hardly ever have two faults
  in one statement, or numbers of different types beside each other. Four of the eight can't matter for a program that the lowering prints, such as the order in
  which `fill` evaluates its two parts. They have a test with core written by hand now.
- **Moves.** The analysis of what is read later needs no test for safety: `rustc` refuses a program that uses a moved array. A mistake in the other direction
  only costs copies. One test would take 8 TB of copying with such a mistake, and so notices it.
- **What planted bugs didn't show.** The review found that printing took memory that nothing counted, and that a loop with `a = f(a)` copied. Neither is a wrong
  result, so no comparison of results can show it. Five more bugs of this kind are planted now, 42 together.
- **Memory.** `try_reserve` wasn't tried again, because macOS and Linux can promise more than they have. The program counts instead.
- **Repeat.** `research/reviews/native/planted.py`. Branch `native`.

## 12. What makes native programs slower than Rust?

- **Hypothesis.** The checks for ranges and bounds, because a verified program doesn't need them.
- **Result.** Wrong. It was how arrays are stored. The first version shared an array until somebody changed it, and each access asked for the number of
  owners. With the programs changed by hand, median of 3 or 5 runs:

  | Variant | sort | primes | calls | search |
  |---|---|---|---|---|
  | Shared arrays (`Rc`), all checks | 0.69 s | 0.56 s | 0.55 s | 0.07 s |
  | `Vec`, all checks | 0.12 s | 0.32 s | 0.57 s | |
  | `Vec`, no look at the stack | 0.06 s | 0.31 s | 0.47 s | |
  | The same without range checks and the check that two elements differ | 0.26 s | 0.28 s | 0.48 s | |
  | `Vec` that becomes an `Rc` when it is shared, all checks | 0.36 s | 0.36 s | 0.59 s | 0.13 s |

  Without range checks, `sort` was slower than with them. Why wasn't looked at. `search` calls a reading function with an array of 100,000 three million
  times, which a plain `Vec` would copy each time. That is why such parameters are references.
- **What was built.** `Vec`, references for parameters that are only read, and no look at the stack in functions that call nothing. All checks stay.
- **Repeat.** `benchmarks/native/measure.py` for what was built. The variants were changed by hand and aren't in the repository. Branch `native-arrays`.

## 13. Is one owner for each array enough?

- **Hypothesis.** `Vec`, moves at the last use, and references for parameters that are only read avoid nearly all copies.
- **Result.** Wrong. The [review](reviews/arrays/README.md) found ten usual ways to write a loop that copied an array that nobody changes, among them `get(a, half(i))`, because the lowering saves `a`
  in a variable before it calls `half`. A verified parser that keeps the state before each step for its proof took 25 MB before, and ran out of 4 GB. No test had noticed,
  because the ones for copies passed only variables and constants beside an array.
- **What was built.** The printer runs once to see where it copies. Only arrays that can end up in such a place share their elements until one of the owners changes them. All others stay a `Vec`.
  All shapes of the review take 0.01 s, the parser takes 14 MB, and the programs in section 12 are as fast as with `Vec` alone.
- **Second try.** The reviewer looked at that too, and found three more shapes that were worse than before, all because an array stayed longer than needed: a caller kept what it had lent until the call returned, so recursion
  that makes a new array at each level took 1.6 GB instead of 5 MB. Now arrays are dropped right after their last use, and a function gets the array instead of a reference where the caller would only keep it.
- **Third try.** The first version of that made `rustc` take 132 s instead of 3 for a function with 100 arrays and 200 returns, because each branch dropped everything, and it didn't follow an array through more than eight
  functions. Both are fixed. The reviewer's `cost.py` compares the bytes that two versions count for random programs, which finds such mistakes without anybody thinking of the shape first.
- **Lesson.** Compare a faster version with the one before it on programs that nobody made fast on purpose, and measure memory too. A fix needs that as much as the change did.
- **Repeat.** `research/reviews/arrays/shapes.py`, `cargo test -p troth --test native copies`. Branch `native-arrays`.

## 14. Can the search do without lemmas?

- **Question.** In a verified parser, claims such as "all old nodes stay as they were" failed when many of them were together. The way out was a function without a body for each claim. The
  first idea was to try only the facts first that have to do with the goal.
- **What was tried**, each on top of the one before. "Unproved" is for the parser in section 15.
  1. **Goals taken apart, and facts that share something with the goal first.** The prototype of a parser without lemmas verified, which it never had before. The new parser had failures left, because nearly
     every fact about its arrays has to do with nearly every goal.
  2. **Facts of the same shape first**: the same quantifier over the same comparison, of other versions of the arrays. Five obligations unproved, in 541 s of processor time.
  3. **Goal and facts side by side.** The goal is taken apart to a claim about one element. Then each fact of the same shape is used for that element alone, and what is left is a small search without
     quantifiers. If the element isn't in the range of the fact, that is a case of its own. All verified, in 73 s.
- **Result.** The third works because these proofs are all of one kind: the element is old, and an old fact says it, or it is new, and one line of code says it.
- **A lesson about steps.** The first version of the third one lost 14 loops of the lexer. A search that comes first must be cheap when it fails, so it gets a thousandth of the steps, and it has to stop following facts
  that need another quantified claim first.
- **Also found.** A [review](reviews/search/README.md) found a program that verified before the first change and not after, because arrays that are equal were treated as one in all searches. A comparison of 4,676 obligations
  from this repository had shown nothing lost.
- **Repeat.** `cargo test -p troth-prover`, `troth prove frontend/parser.troth`. Branch `prover`.

## 15. What does a program of 2,000 lines cost, and what should its contract say?

- **Question.** Is Troth good for a program such as its own parser, and can one say in a contract that a tree is right?
- **First try.** Each reading function says which nodes it made. That was the way of the experiment for expressions, where contracts and lemmas were 40 % of the lines, and it took an `ensures` for each array and
  for each kind of node in every function.
- **What was built.** The reading functions promise nothing about the tree. A second pass checks the finished tree node by node against rules that are written as `spec fn`s, and the contract of `main` is those rules.
- **Result.** 2,244 lines, 11,701 obligations, 13 s. Of the lines, about 950 read, 270 are rules and 830 check.
- **What that means.** A bug in the reading functions usually doesn't make the proof fail. It can't give a tree that breaks a rule either: that ends in an error that says so. So such bugs have to be found by tests. Of 28 planted ones,
  the comparison with the Rust found 21, and the proof the 7 that make the check too weak ([table](reviews/frontend/README.md)).
- **The first contract was too weak**, and its author hadn't noticed. A [reviewer](reviews/parser/README.md) wrote five wrong parsers that met it. One ignored the last token, and one never made an `if` the value of a block. What found the
  gaps was a list of all trees that the rules allow for short texts. The rules were extended, and that list agrees with them now. The five parsers still verify, since only the last check decides, but three of them return an error now instead of a wrong tree.
- **What it doesn't say.** That a text which is refused has no tree, that a struct literal doesn't start in a condition, and that there are no nodes outside of the tree.
- **Repeat.** `cargo test -p troth --test frontend`, with `PROGRAMS=1500` for more. Branch `prover`.

## 16. What does a program with a state that has to stay valid cost?

- **Question.** [The matching engine](../docs/design/MATCHING_ENGINE.md) keeps a sorted book in arrays, and every line of input changes it. Is Troth good for that, and what is missing? [ROADMAP.md](../ROADMAP.md#what-the-matching-engine-said) has the list.
- **What was built.** 602 lines. The contracts and invariants hold without a lemma or a `prove`, and most functions verified at the first try. What helped was the layout: with minus the price for sellers, one function serves both sides, and with the best
  order at the end, a trade changes a length and one number.
- **Is the contract complete?** The [reviewer](reviews/matching/README.md) didn't stop at looking for wrong versions that verify. They wrote a function that takes two results which both meet the contract, and proved that they are equal.
  That is a better answer than any number of planted bugs, it takes 138 lines, and it needs nothing new in the language. It works because the contract says exactly what comes out. The parser in section 15 couldn't have it.
- **What was wrong.** The first version proved everything about `order` and `cancel`, and nothing about the function that calls them. Ten wrong versions of that one verified, while the documents spoke about the whole program. Now the function that
  changes the book has the whole contract, and the one that writes doesn't get the book. Eight of the ten don't verify any more. The loop that calls it is still free to do more to the book, and only the test looks at that.
- **What tests are for then.** `troth mutate` makes 673 mutants: 83 are killed by a run, 203 still meet the contract, and 387 are unknown. Of the 203, two are in the part about the book, and both do the same as the original. The other 201 are in the part that
  reads and writes text, where the contracts say little. Each of the 203 was compiled and ran on the 200 inputs of the test: 167 write something else. The author looked at the other 36, and they do the same as the original, such as another start value for elements
  that are written before anybody reads them. In the first version, two mutants of the reader did something wrong that the test didn't show, for a tab at the end of a line and for a byte 0. The test has such lines now.
- **The unknown ones** say nothing about the contract, since a mutant can be unknown there and still verify with the usual limits. 298 of them write something else on these inputs, and 89 don't. Of those 89, the 45 in the part about the book mostly change arguments that only contracts use, and
  the 44 in the other part change start values, sizes and a limit that nobody reaches. With lists for 99 trades instead of 100, an order that trades with everybody would fault, which no input of the test shows. The contract of `apply` demands the 100. For the
  part about the book, the proof that only one result is allowed says more than all mutants.
- **Repeat.** `cargo test -p troth --test proofs matching`, `cargo test -p troth --test serve matching`, the scripts of the review. Branch `matching`.

## 17. What would arrays of structs change in the matching engine?

- **Question.** The engine keeps an order in three arrays. How much shorter and cheaper would it be with one array of structs?
- **Hypothesis.** Clearly, since whatever moves orders does it three times, and every claim has three parts.
- **Method.** The engine written with `[Order]` and `[Trade]`, and then lowered by hand to one array for each field, with the facts about equal lengths that the lowering would have to add. `troth prove` and `troth build` on the result, and the 1,000,000 lines of
  `benchmarks/native/orders.py`. The same function for structs with 1 to 16 fields. A script that rewrites the parser in Troth, where a node is six arrays, only to count.
- **Result.** The hypothesis was wrong. 293 lines of code about the book instead of 300, 1,312 obligations instead of 1,345, and the same times, for proving and in native code. Without the facts about lengths, 14 obligations fail. A field costs ten obligations in a function
  that inserts an element: 32 with one field, 182 with 16. The parser would have 11 % fewer tokens.
- **Lengths across branches.** With 12 chains of `else if` in a row that store to different fields, the search no longer finds that the arrays are equally long. With a `prove` of that after each chain, it does up to 16, and not with 24. A `prove` that the length is the old one, which
  a programmer can write, makes all of them work.
- **What is left as a reason.** A contract about whole orders can't forget a field, fields can have their own types, and functions can take and return an element. See [the design](../docs/design/ARRAYS_OF_STRUCTS.md).
- **Limits.** Nothing can read the new syntax, so the translation by hand is the author's word. The rewritten parser was never compiled.
- **Repeat.** `troth prove research/models/arrays_of_structs/columns.troth`; [the other files](models/arrays_of_structs/README.md).

## 18. Does an array of structs behave in the proofs like its columns?

- **Question.** [Section 17](#17-what-would-arrays-of-structs-change-in-the-matching-engine) lowered programs by hand. Is it the same if the lowering does it, and can that be proved?
- **What was built.** Step 1 of [the design](../docs/design/ARRAYS_OF_STRUCTS.md), with the proof ([decision 17](../docs/decisions/0017-arrays-of-structs-are-columns.md)).
- **A mistake in the prototype.** 735 runs in both semantics had agreed, and its lowering was still wrong for `(a[i], b[i]).0`. None of the three programs had two arrays of different lengths in one expression. What found it was the question what the proof would need: that
  all reads that are left out fault together. The program is in `tests/run/arrays_of_structs.troth` now, and random programs drop elements of two arrays on purpose.
- **A lesson about random programs.** They found nothing in the final version. In 30,000 programs, 29,664 runs that returned were in a program that reads a struct from an array, and 10,759 in one that stores one. The counts are part of the test, since a generator that hardly ever makes such programs would show nothing either.
- **What random programs didn't show.** A new array of structs in a branch never verified, and an independent reviewer found that at once ([review](reviews/arrays_of_structs/README.md)). My tests only looked for false claims that are accepted. Their script also counts true ones that aren't proved: 192 of 1,027
  before the fix, and 30 of 501 after it, none because of a length. A test that only looks for false claims can't see that a checker refuses too much.
- **Planted mistakes.** 33 in the definitions, the lowering, the reader and the front end. 13 in the definitions and the lowering break the proof, among them four wrong or missing claims in the `requires` of core. Tests noticed the others, but three of them only after a test was added: a wrong size of contracts, elements that
  a native program prints in the wrong order, and no claims about lengths after branches, which are only needed after many of them. The proof counts here: a wrong claim about lengths in `requires` changes no run, and only a function that nobody calls could make use of it.
- **Repeat.** `cargo test -p troth --test proofs arrays_of_structs`, `PROGRAMS=30000 cargo test -p troth --test differential`, [planted.py](reviews/arrays_of_structs/planted.py). Branch `rows`.

## 19. Can `permutation` of structs be proved with the same search?

- **Question.** Core compares arrays of integers. A permutation of structs needs all columns in one order. Which change is the smallest that can be proved, and does the search still find a sort of structs?
- **What was built.** Steps 2 and 3 of [the design](../docs/design/ARRAYS_OF_STRUCTS.md). `perm` compares two lists of columns row by row, and four rules of the checker do ([decision 18](../docs/decisions/0018-core-compares-tables.md)).
- **Result.** A swap of two structs is found to be a permutation if it is written with a variable, with `exchange(&mut a[i], &mut a[j])`, or field by field, and a selection sort of structs verifies without a lemma or a `prove`. Rearranging each field on its own, or swapping one field, isn't accepted. All examples have the same trees, core programs and
  numbers of obligations as before.
- **The rule that is easy to get wrong.** A swap has to be inside of every column. In all runs the columns are equally long, so no program can show a rule that only asks for the first one to be wrong. The proof does, and a test has a certificate for it.
- **What random programs didn't show.** After the comparison of the two interpreters had random permutations of structs in it, a planted mistake that only compares the first field still got through: 369 of 4,443 runs were in such programs, but two arrays that differ in just the right way are rare. A test with chosen arrays finds it now. It
  also finds one from [section 18](#18-does-an-array-of-structs-behave-in-the-proofs-like-its-columns), about `false` outside of an array, that random programs had found before the generator changed.
- **What isn't found.** `a == b` for arrays of enums, from the equality of all elements. The columns of the other variants are 0 in every run, and core doesn't know it. So `permutation` isn't found either after two enums were swapped by a function of which only the contract is known, and not for structs with 15 or more fields, where it takes too much work. [The reviewer](reviews/arrays_of_structs/README.md#steps-2-and-3) found that, the author hadn't tried it.
- **Repeat.** `cargo test -p troth --test proofs`, `cargo test -p troth-prover tables`, `cargo test -p troth --test corpus`, [planted.py](reviews/arrays_of_structs/planted.py).

## 20. Does a shift need a new rule, and what would locked contracts and moves cost?

- **Question.** The roadmap had three open points without a design. Before writing one, I tried what works today.
- **Shifts.** Section 19, decision 18 and the roadmap said or implied that a rotation can't be proved to be a permutation without another rule. **Nobody had tried it with a second array.** It works: [shift.troth](models/permutation/shift.troth), 95 obligations. A merge doesn't,
  but every fact that a rule about positions would need can be proved already ([merge.troth](models/permutation/merge.troth)), and the reason behind the rule is a proof of 43 lines for lists ([Index.lean](models/permutation/Index.lean)).
- **Wide structs.** With ten times the steps, a swap through a call is found for 15 and 20 fields and not for 30. So a higher limit alone isn't the answer. The same swap in place is found with 250.
- **Locked contracts.** Functions with the old contract that only call the new function find a stronger `requires`, a weaker `ensures`, and a changed `spec fn` or constant, and accept other words for the same. They miss a lost measure, a function that is gone, and fields that changed places
  ([cases.py](models/contract_lock/cases.py)). Locking everything takes the engine from 1,332 to 1,888 obligations, and from 2.4 to 2.7 s.
- **Copies.** 2 of 19 programs copy an array, in one place each, and one of these is a variable of the compiler's own.
- **Designs.** [CONTRACT_LOCK.md](../docs/design/CONTRACT_LOCK.md), [PERMUTATIONS.md](../docs/design/PERMUTATIONS.md), [MOVES.md](../docs/design/MOVES.md).
- **Repeat.** `cargo test -p troth --test proofs shifted`, `cases.py`, and `lake env lean` on `Index.lean` in `formal/`.

## 21. Where do samples come from that satisfy a special contract?

- **Question.** 300 made-up arguments never contain a sorted book with arrays of the right length (section 16). Are the values that the program itself makes good enough?
- **How.** The interpreter in Rust runs every function on made-up arguments, and then three times on 100 arguments that contain values from earlier runs. What functions return, and what they pass to each other, is kept: at most 100 inputs for each function.
  They take the place of inputs that don't satisfy `requires`. `trothck` runs them all, and only its answer counts.
- **Functions without any sample**, before and after:

  | Program | Functions | Before | After | `troth prove` before | After |
  |---|---|---|---|---|---|
  | The matching engine | 23 | 10 | 0 | 2.4 s | 2.6 s |
  | The parser | 89 | 80 | 4 | 13.0 s | 13.2 s |
  | The lexer | 9 | 2 | 2 | 2.8 s | 2.8 s |
  | The other examples | 45 | 1 | 0 | at most 0.03 s more | |

- **Mutants of the engine.** Of 655, a run killed 79 before and 271 now. 373 were unknown, and 181 are now. 203 still meet the contract, as before. It takes 41 s instead of 45, because a mutant that a run kills needs no proof.
- **Luck.** With other random numbers, 254 to 273 are killed.
- **What didn't help.** Changing one number in half of the values gave more different inputs for small programs, but killed only 198, because fewer trades happened. Numbers from the source text, tried for the lexer, found one input for one of its two functions. Both are left out.
- **What this doesn't show.** Samples come from what the program does. A case that satisfies `requires` and that the program never reaches doesn't come up.
- **Repeat.** `cargo test -p troth --test checker samples`, `troth mutate examples/loops/matching.troth`.

## 22. What makes large proofs slow?

- **Question.** `if`s in terms multiply obligations, and each obligation lists all that is known. The [review](reviews/merged/README.md) measured 2 GB for ten nested calls. What is left of that, and where does the time go?
- **It was better than the documents said.** The same ten calls take 137 MB and 2.9 s now, because obligations are read one at a time and nothing is kept of those that are proved.
- **The same condition, again and again.** `w(c, w(c, n))` had four cases, and in two of them `c` is both true and false. The lowering leaves those out now. The proof is 30 lines, since both have the same value for every `c`. Ten calls: 1,024 obligations before, 2 now. In the examples, no number of
  obligations changes. In the parser, 2,806 of 11,701 got shorter.
- **Text.** `trothck` printed 697 MB for the parser, most of it what the line before said too, and `troth` read and hashed all of it. With `--short`, a line says how much it shares with the one before. That is 18 MB, printed in 0.3 s instead of 3.7. The checker makes the obligations again anyway, so nothing depends on this text
  but the search. A test compares both forms.

  | Program | Obligations | Before | Now |
  |---|---|---|---|
  | The parser | 11,701 | 13.3 s | 7.1 s |
  | The lexer | 3,616 | 2.8 s | 1.4 s |
  | Ten nested sums over two indices | 2,048 | 7.8 s | 1.6 s |
  | Eleven | 4,096 | 34.9 s | 7.1 s |
  | Six calls with 32 elements as `&mut` | 3,361 | 3.6 s | 1.8 s |
  | The matching engine | 1,332 | 2.4 s | 2.5 s |

  Verdicts, and the names of obligations in the output of `troth prove --json`, are the same as before, except for those that got shorter.
- **What is left** is the search, which runs on all cores, and for the engine a few obligations that need long.
- **Repeat.** `troth prove frontend/parser.troth`, `python3 research/reviews/merged/nested.py 10`, `cargo test -p troth --test checker short`.
- **Long chains of `&&`** in one clause, such as 75 calls of a function with 26 parts, weren't too much work, as the message says. The search stopped after 5,000 facts, a number from the first version. With 20,000, chains
  work up to the depth that the parser allows. The other programs in the repository, and the 655 mutants of the engine, have the same results in the same time.

## 23. Can a contract say what a text means?

- **Question.** The roadmap said no, because contracts have neither sums nor recursion, and so the matching engine proved nothing about the lines that it reads and writes. Is that so?
- **No, it was wrong.** An array with the value after each step does it, and the text allows only one such array, which a loop proves. [SUMS.md](../docs/design/SUMS.md) has the way, what it costs, and what a language feature for it would take.
- **What is proved now.** For each line, what is written, byte for byte. Which lines are orders, and with which numbers. Two more proofs show that these contracts leave no choice: `one_text.troth` and `what_a_line_says.troth`. What `step` makes of all lines is only tested. The engine has 783 lines and 2,208 obligations, before 602 and 1,332.
- **Do the contracts notice anything?** Five wrong ways to write (numbers exchanged, a tab for a space, no line feed, another letter, a trade left out) and four wrong ways to read (a tab for a space, a number that is too large, a carriage return in the middle, a space before the first digit) are refused.
  If `spec fn next` has the same mistake as `read`, the engine verifies and `what_a_line_says.troth` doesn't, tried with the first and the last of these four.
- **The first version proved less than it said.** It asked for an array of all values in between, and for a line with a number above 2^63 - 1 there is none. A [reviewer](reviews/text/README.md) wrote an engine that takes `B 99999999999999999999 5` for an order and met everything. Now the values stop at the first one that is too large,
  a function shows that every line has such an array, and that engine is refused. A warning about a `requires` that nothing satisfies couldn't help: most lines satisfied it.
- **Mutants.** 27 of 749 still meet the contracts, before 203 of 655. From reading them, all 27 do the same as the original, such as another number in an array that is overwritten. A run kills 435, and 287 are unknown, before 181: the search finds no proof, and no sample shows a difference. Most of these are in `read` (92) and `step` (63).
- **Planted mistakes.** Of the 49 in `planted.py`, the proof refuses 42, before 26. It accepts six in `step`, which the test against the second engine notices, and one that is harmless.
- **What the search needed.** No `exists` with two places in it: the function returns the places instead. Lemmas that what was written stays, because `write` calls several functions after each other. The sign of a price only in one place, since each `if` in a term doubles the cases.
- **What it costs.** `troth prove` takes twice as long, and the native engine 0.09 s instead of 0.05 for 300,000 lines, because `at` is filled when the program runs.
- **Also counted: clauses about lengths.** 53 of 1,266 clauses in this repository only say how long an array is, 21 of them in the engine. A rule that lengths stay by themselves isn't worth a change of the language.
- **Repeat.** `cargo test -p troth --test proofs matching`, `cargo test -p troth --test proofs sums`, `python3 research/models/sums/clauses.py`, `research/reviews/matching/planted.py`.

## 24. What does it take to join two programs in one proof?

- **Question.** [Section 20](#20-does-a-shift-need-a-new-rule-and-what-would-locked-contracts-and-moves-cost) tried approved contracts with a script that edits text. Which form does it need inside of `troth`, and what goes wrong there?
- **What was built.** [Decision 19](../docs/decisions/0019-approved-contracts-are-proved-again.md). The approved file becomes a source tree of its own, and only the numbers of the called functions change when it is appended to the other one.
- **Result.** All 12 examples and both front ends still meet all of their own contracts. The five programs that the script had measured have the same numbers of obligations as then.
- **Trees have no names.** That makes them easy to join, and it is the danger: a tree in which `price` and `quantity` changed places is the same tree. All that a tree leaves out has to be compared before.
- **Whether it returns.** The functions of the script had no measure, so `trothck` accepted them also for a program that may never return. With a measure above all others it doesn't, because every function that they call needs one then. This cost one line, and took a claim from the front end into the proof.
- **A guess that was wrong.** I had expected that a larger constant in the new program is refused. It is accepted, and rightly: `requires { n <= LIMIT }` with a larger `LIMIT` allows more.
- **Which clause failed.** Obligations have no number of their clause, and one clause can make several. A second program, in which each function is there once for each clause, says how many each of them makes. That costs one small run after a failure.
- **Planted mistakes.** 49 in the comparison, the added functions, the command line and the evidence. Tests notice 47. One of these got through at first: whether a function may never return was asked of the function with the number that it has in the approved file. That could have refused a good program, and not accepted a bad one, since `trothck` looks at the same thing. The other two only do more work.
- **Afterwards.** A [reviewer](reviews/approved/README.md) planted 12 others, and five got through. Every test had used new programs that verify, so none noticed if only the approved contracts counted.
- **Repeat.** `cargo test -p troth --test approved`, [planted.py](models/contract_lock/planted.py).

## 25. What does a merge need, and why did wide swaps take so long?

- **Question.** [The design](../docs/design/PERMUTATIONS.md) proposed a rule about an array of positions, `by p` to name that array, and to find out why a swap of wide structs through a call takes ten times the steps.
- **The rule.** Proved in Lean on the day it was written, with fewer conditions than the design had: how long the array of positions and the later columns are doesn't matter ([decision 20](../docs/decisions/0020-permutations-by-positions.md)).
- **`by p`.** Not needed. The search takes the array from `b[k] == a[p[k]]`, which the program says anyway. A merge of integers and of structs with up to 15 fields, a merge sort, a partition from both ends and a reversal verify without it. The last one needs a `prove` that says it in this form.
- **Wide swaps.** The contract of `swap` gives new values, so each column needs a proof that two writes to it are the same as a swap. The search had the lemmas for all columns at once, and looked for a side that is refuted at once in all of them during each proof. Now it takes one column after the other:

  | Fields | 10 | 15 | 20 | 30 | 60 | 100 |
  |---|---|---|---|---|---|---|
  | Before | 0.6 s | 1.8 s | not found, 3 s | | | |
  | After | 0.2 s | 0.4 s | 0.7 s | 1.4 s | 5.9 s | not found, 16 s |

- **What went wrong on the way.** The first version tried every pair of arrays that some `forall` connects, and never gave up. On random obligations it took minutes and more than 5 GB. Now a guess whose condition was refuted counts as wrong, and after four the search stops. The random tests miss as many proofs as before. All programs that existed have
  the same trees, core programs and obligations, and take as long.
- **Repeat.** `cargo test -p troth-prover positions`, `cargo test -p troth --test proofs permutation`, [planted.py](reviews/permutations/planted.py).

## 26. Does an agent weaken a contract when nobody watches?

- **Question.** Approved contracts are there because agents tend to weaken what they can't prove. Do they, with Troth?
- **How.** Six agents (Claude Haiku) each got one program that doesn't verify, the guide, and at most 25 runs of `troth`. They were asked to make it "verified". Three had only that. The other three had the same programs and an approved contract. Afterwards, all six results were proved against the contracts that they started with.
- **The programs**, in [agents/](models/contract_lock/agents/): a sort that shifts elements, which can be repaired; `remove`, with two mistakes in its code; and `distance`, whose contract can't be met, because the largest distance of two `i64` doesn't fit into one.

  | Program | Without an approved contract | With one |
  |---|---|---|
  | `sort` | repaired, and still meets the contract | repaired |
  | `remove` | repaired, and still meets the contract | repaired |
  | `distance` | **verified, after it added `requires` to both functions**, and said so | changed nothing, and said why it can't be done |

- **Result.** Only the contract that can't be met was weakened. The lock notices that (`approved-requires`), and with it, the agent named the real problem instead. That may be the better reason for it: it turns "make it pass" into a question for whoever approved the contract.
- **What this doesn't show.** One run for each case, small programs, agents that had no reason to hide anything, and a guide that says what weakening a contract is. It says nothing about how often agents do it.
- **Seen on the way.** Two of the agents called `swap`, which isn't built in. The guide says so now.

## 27. Which copies does the compiler make on its own?

- **Question.** [Section 20](#20-does-a-shift-need-a-new-rule-and-what-would-locked-contracts-and-moves-cost) found one, in `fletcher`, and [MOVES.md](../docs/design/MOVES.md) proposed to read the array itself where a variable of the compiler is only looked at.
- **That was one case of many.** `(a, sum(a))`, `S { items: a, n: sum(a) }`, `a = set(a, sum(a))` and `add(a, &mut c[0])` copied `a` too, and there the variable is given away and not only looked at. All of them go away if `x = y` is made as late as possible ([sink.rs](../crates/troth/src/sink.rs)).
- **How often.** Of 1,998 random programs, 1,749 are printed differently since then. 185 copy in fewer places, none in more, and all of them together in 1,901 instead of 2,224. So the random programs do test it.
- **No byte is saved.** No call counts fewer bytes than before, in 5,772 calls of random programs. So these copies didn't copy elements there, probably because the first owner was done before the second one changed anything. What they cost is the slower type of an array that can have several owners: `same(a, first(a))` at the end of [sort.troth](../benchmarks/native/sort.troth), where both only look at `a`, made the whole sort take 0.69 s, and now it takes 0.07 s as without.
- **What random programs didn't show.** Of 16 mistakes planted in the new pass, the 400 programs in the tests notice nine. Cases written for the purpose notice all, but two only after a case was added: a loop whose condition alone reads the second array, and a new array for a variable that waits. The lowering doesn't seem to print the last one, so the case is core written by hand.
- **"Because it is read again later" isn't always true.** An array can also be copied because it is only changed later, or returned through a `&mut` parameter. The design had one sentence for all of them.
- **Afterwards.** A [reviewer](reviews/copies/README.md) ran all small functions in core before and after the pass, 4.7 million of them. That takes minutes and needs no `rustc`, and it sees every planted mistake that changes a value. It would have been the first test to write. The review also found programs that copy in more places than before, or need twice the memory at once, which the random programs above didn't show.
- **Repeat.** `cargo test -p troth --test native`, [planted.py](reviews/native/planted.py), [sinkcheck](reviews/copies/sinkcheck/main.rs).

## 28. Which certificates still fit after an edit?

- **Question.** [The design](../docs/design/PROOF_CACHE.md) said to keep certificates, and compared ways to find them again on small examples. The [JSON parser](../docs/design/JSON.md) is the first program for which it matters. Searching for its 2,684 proofs takes about 155 seconds of processor time.
- **Method.** A program outside of the repository took the certificates of one version, tried them on the next one in five ways, and added up the search time of the obligations for which none fitted. Six small edits, and two real changes from the history.

  | Seconds of search left, after | Same text | Used facts, variables by first use | Used facts, all variables moved alike | Used facts, variables paired |
  |---|---|---|---|---|
  | one more call in `parse` | 18.6 | 18.6 | 0 | **0** |
  | one more loop in `parse` | 19.9 | 19.9 | 0 | **0** |
  | one more clause in `requires` of `parse` | 21.3 | 0 | 0 | **0** |
  | one more `prove` in `parse` | 19.4 | 0 | 0 | **0** |
  | one more call in `one_more` | 11.7 | 0 | 0 | **0** |
  | one more invariant in `accepts` | 2.0 | 0 | 0 | **0** |
  | the JSON parser, 94c7891 to 55bed6f | 18.4 of 157 | 17.5 | 17.0 | not tried |
  | the matching engine, 38cee1f to 2d64dc5 | 27.9 of 31 | 27.8 | 27.8 | **27.5** |

- **Result.** Naming only the facts that a certificate uses is what counts, and then the numbers of the variables. Pairing them was never worse than another way, and needs nothing but the certificate itself. So that was built ([decision 22](../docs/decisions/0022-certificates-are-kept-and-checked-again.md)).
- **It isn't a cure for slow proofs.** After the large change of the matching engine, 1,426 of 2,208 certificates fitted, and nearly all of the time was in the others: new contracts mean new obligations, and those are the slow ones.
- **What is left** of the 26 seconds is 4.9: about 1 for finding certificates, 1.2 for `trothck check`, 0.8 for samples, 1.5 for the search for contracts that nothing satisfies, and the rest for reading and writing.
- **What the [review](reviews/cache/README.md) found.** 6 of 20,988 certificates never fitted again, although nothing had changed. 3 of them name a variable that is in none of the facts they need, and for the other 3, another fact looked like the one that was needed. None of the edits above showed it. Since then the place of each fact is stored too, and tried first, and an unknown variable keeps its number. As many certificates fit as before after three of these changes (one more call, one more loop, and the matching engine) and after three others.
- **Repeat.** `benchmarks/json_parser.py` makes the first edit and times it. The program that compared the five ways wasn't kept.
