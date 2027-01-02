# Roadmap

The long-term goal is a practical systems language, for software where correctness matters and that AI agents may write:
native code without a garbage collector, contracts, effects in signatures, fast incremental checking, and evidence that anyone can
check again. One rule stays the same throughout: anything may propose, and only a proved checker decides.

"Done" means that it runs, is tested, and is documented.

| Phase | State |
|---|---|
| 0 Research and decisions | Done for the first milestone: pinned references, analyses, decisions, threat model |
| 1 Minimal executable core | Done without recursive types and generics. A program can be in several files, which share one set of names |
| 2 Ownership and effects | Started: `&mut` parameters, defined as copy in, copy out. No ownership, moves or effects |
| 3 Verification | Contracts, obligations, certificates and termination measures work. No abstract interpretation and no solver |
| 4 Incremental | Measured. Not worth it for the examples, but for [the JSON parser](#what-the-json-parser-said) it would be. Every run searches and checks everything again |
| 5 Native code | Started: `troth build` prints core as Rust for `rustc`. Tested, not proved |
| 6 Specification validation | Started: vacuity warnings, sample runs, mutation tests, no index out of bounds in contracts, approved contracts |
| 7 Simulation, 8 Applications, 9 Advanced guarantees, 10 Ecosystem | Not started, except termination from phase 9 |

## Next

The four points that stood here are built, since 2026-12-31. Each says what it leaves open. What comes after them [is the owner's to decide](#for-the-owner-to-decide).

1. **More in `permutation`. Done for now.** A swap is found to be one, also of structs ([decision 18](docs/decisions/0018-core-compares-tables.md)), and elements that are shifted are with a second array that only the proof reads. A merge into a new array is with an array that says where each element came from, by a new rule in the checker ([decision 20](docs/decisions/0020-permutations-by-positions.md)). Open: elements with most enums, and claims about how often a value is there.
2. **Input and output**: a verified function `step(state, input) -> (state, output)` runs in a small trusted loop, in `trothck` or natively
   ([decision 16](docs/decisions/0016-programs-that-run-in-a-loop.md)). It reads and writes bytes and nothing else. Effects in signatures come after that, if at all ([design](docs/design/EFFECTS.md)).
3. **A held-out copy of approved contracts** that a new version still has to meet, because agents tend to weaken a
   contract that they can't prove. **Built** as `troth prove --approved` ([design](docs/design/CONTRACT_LOCK.md), [decision 19](docs/decisions/0019-approved-contracts-are-proved-again.md)). Its [reviewers](research/reviews/approved/README.md) didn't get past it, and an agent that couldn't meet a contract said so, instead of adding a `requires` ([test](research/LOG.md#26-does-an-agent-weaken-a-contract-when-nobody-watches), one run for each case).
4. **Moves** in the language, so that it is an error or at least visible where an array is copied. [The design](docs/design/MOVES.md) advises to show the copies and to leave the language as it is. That is built: `troth build` notes each copy, and `--no-copies` refuses them.
   Whether the language needs more is open until the notes show it. Native code already moves an array that nothing reads later ([decision 15](docs/decisions/0015-native-code-through-rust.md)). `&mut` arguments work for variables, fields and elements of arrays, as in
   `swap(&mut a[i], &mut a[j])`, where `i != j` is an obligation ([decision 14](docs/decisions/0014-elements-as-mutable-arguments.md)).

### What the matching engine said

[The matching engine](docs/design/MATCHING_ENGINE.md) was the first larger program that isn't a compiler: 602 lines, 1,345 obligations, and no lemma or `prove` in it. It was written to find out what
is missing. In this order:

1. **Arrays of structs. Built since then.** An order was a struct, but a list of orders had to be three arrays. So whatever moved orders did it three times, and every claim about them had three parts. The engine uses an array of orders now. It isn't
   shorter or faster, but its contracts [speak of whole orders](docs/design/ARRAYS_OF_STRUCTS.md#what-came-out-differently).
2. **Samples that satisfy `requires`. Built since then.** `troth prove` and `troth mutate` only made up arguments. A book that is sorted, with arrays of the right length, never came up, so ten functions got
   the warning that nothing may satisfy their contract, and no run killed a mutant of them. Now samples also come from [runs of the program](research/LOG.md#21-where-do-samples-come-from-that-satisfy-a-special-contract), and none has the warning.
3. **Text. Built since then.** Until 2026-12-31, this page said that a contract can't say that some digits are those of a number, because it has neither sums nor recursion. That was wrong: it can, with [an array of the values in between](docs/design/SUMS.md). The engine's contracts say now what is written for each line, byte for byte, and which lines are orders. That `step` does this for every line is only tested.
   A copy of a part of an array is a loop with an invariant every time.
4. **What a function leaves alone.** A function that adds bytes to a buffer has to promise that the length of the array stays, and each loop that calls it has to say it again. **Counted, and not worth a feature yet:** 53 of the 1,266 clauses in the programs of this repository only say how long an array is ([count](research/models/sums/clauses.py)).
5. **Parameters for contracts.** One function serves both sides of the book, and gets the range of prices as two arguments that it uses only in its contract. Three functions do that, all of them in the engine, so this can wait too.

What didn't hurt: mutable arguments for two sides of one struct, constants, `match` in contracts, and termination, where every measure was obvious. Moves would have changed nothing: `troth build --no-copies` accepts it.

### What the JSON parser said

[The JSON parser](docs/design/JSON.md) is the second larger program that isn't a compiler, and the first in several files: 917 lines of code in five files, 2,684 obligations. It accepts a text of up to 10^12 bytes exactly if its specification of RFC 8259 calls it JSON, and that is proved.
About 280 lines run, 105 are the specification, and about 530 are there for the proof. The matching engine needed no lemma and no `prove`. This one needed 18 functions that are nothing but proof, and 60 `prove`s, because of "exactly", and because a number and a string are found by searching for where they end.

It was written to find out what is missing. In this order, with counts from the program as it is:

1. **A proof that isn't made again. Built since then** ([decision 22](docs/decisions/0022-certificates-are-kept-and-checked-again.md)). With `TROTH_CACHE`, `troth prove` takes 5 seconds for a program that was proved before or has a small change, `troth build` 8, and `troth serve` 5.5 before it answers. What follows was before. `troth prove` takes 25 seconds and 160 of processor time, `troth build` 50, because it proves the program a second time for the loop around `step`, and `troth serve` 25 before it reads a byte. Checking the certificates takes 1.3. The search takes about 80 % of the time, and ten obligations half of that.
   For most of the small examples, it was 3 to 15 %, and [the advice](docs/design/PROOF_CACHE.md) was to wait until larger programs change the picture. This one does. Keeping certificates between runs changes nothing about what has to be trusted. It would have saved most of the waiting in this work: a change in one function meant half a minute, or a copy in which the others are left out, which needed a script of its own.
2. **A definition that stays closed.** Every `spec fn` is expanded wherever it is used. The first version read tokens and brackets in one loop, which had 250 facts at each step, and the search gave up on 19 of 212 obligations after 353 seconds of processor time. So the program makes two passes now, and that is for the proof alone. It still takes four times as long as the parser of Troth, with a fifth of the obligations. 30 to 35 of the 87 `spec fn`s, depending on who counts, only cut a claim into parts that the search can use one at a time,
   and there are five kinds of bad tokens where one would do. Today only the contract of a function hides anything.
3. **A claim about what another function returns.** A contract speaks of its own arguments and result. So "whatever comes in, `start` and `step` answer it rightly" is a function that calls them, and what it claims is in its body as much as in its contract. Two reviews in a row found wrong programs that were verified, because the claims were about something else than they seemed:
   first about `parse` and not `step`, then about any state instead of the ones that `start` and `step` make. Now the claims are 61 lines that somebody has to read, with a loop. If a contract could speak of the result of a call or of a whole run, it would be a few. Four wrong programs were verified on the way because of this: [one that refuses everything](research/reviews/json/claims/always_refuses.troth), [one that begins with a bracket nobody sent](research/reviews/json/claims/wrong_start.troth), and [two that refuse with one function and are proved right about another](research/reviews/json/two_steps.py). Point 6 let [a fifth](research/reviews/json/claims/forgets.troth) through.
4. **Code that calls a `spec fn`.** At least ten predicates are written twice, once for the contract and once to run, such as "is this a hexadecimal digit" and "may this token stand here". That is about 40 lines, and four of them have a function of their own whose `ensures` says that both are the same. None of the ten has a `forall`, so they could run as they are.
5. **Data that only the proof needs.** `sizes`, one byte for each byte of the text, and two numbers of 8 bytes in each token are computed, stored and never read again. That is 16 of the 42 bytes of a token. The state of the program keeps the tokens and the places of the last answer, only because a contract can't speak of anything but arguments and results.
   The native program needs 20 to 31 bytes of memory for each byte of an ordinary text, and up to 170 if every byte is a token.
6. **A bound on the length of an array.** 26 times, a contract, an invariant or a definition says that something is at most `LONGEST`, or four times that, so that a sum of two positions fits in `u64`. So does the third answer, `too long`, with its flag and its claims, for texts of more than 10^12 bytes. If a contract could rely on "no array is longer than 2^60", all of it could go. In Lean a list can have any length, so this would have to be a rule for creating arrays.
7. **A claim about every element, with another predicate each time.** 12 functions say "for every token: `p(..)`". The lexer and the parser of Troth have 60 such lines. That was [counted before](docs/design/LARGER_LANGUAGE.md#what-the-programs-say), and is so again.

**The three that were asked about before:**

- **Text literals would have saved about 10 lines** of 917. `null`, `true`, `false` and the two messages are spelled out byte by byte, in 3 definitions and in 5 places in the code: 74 of the 234 byte literals. What cost more time than the spelling is that `[b'x']` is an array of `i64` if nothing says otherwise, and the error is reported where it is used, not where it is written. That happened three times.
- **Generics would have saved one loop**, about 8 lines. No function exists for two types. `push` for tokens and `resized` for bytes both make an array longer.
- **A sum in contracts**, `iter`, would have saved nothing. There is no sum. The places of the tokens in the output are an array of the values in between, which the program needs anyway.

**What didn't hurt:** several files. The 130 functions in five files share one set of names, and none was wanted twice. Neither did early `return`, which the proof even needed instead of joining four branches, nor `&mut` arguments, nor termination, where every measure was again obvious. `step` and what it calls to keep its input were proved at the first attempt, and so was the induction that every JSON text is accepted, with 377 obligations.
A bug in the search did: it didn't see that all other structs in an array stay as they are. It is fixed, with [a test](crates/troth/tests/proofs.rs).

### For the owner to decide

**Text as a literal, and generics.** [The proposal](docs/design/LARGER_LANGUAGE.md) advised to build the first with the next program about text, and generics when two functions differ only in a type. That program is written, and [would have saved about 10 lines by the first and one loop by the second](#what-the-json-parser-said). So neither is urgent. Its first part, several files, is built ([decision 21](docs/decisions/0021-several-files-are-one-program.md)).

**A type checker in Lean.** 2,500 lines of Rust would go out of what has to be trusted, and 1,500 to 2,500 lines of Lean definitions would come in, which somebody has to read. The lexer and the parser exist in [Troth](frontend/README.md) as a test of the
language. [The comparison](docs/design/FRONT_END_IN_TROTH.md#the-decision-about-the-rest) advises against a type checker there.

**A step for contracts that compute**, such as a sum: `iter`. [SUMS.md](docs/design/SUMS.md) advises to wait, because an array of the values in between does it today.

Still open, and needed before anyone relies on Troth: **a person who knows Lean and is independent of the project should read the definitions** in `Source.lean` and the
statements in `Statements.lean`. [A guide](docs/READING_THE_LEAN.md) says what to read, and what each definition should say. The owner has accepted the [rules behind them](PROGRESS.md#reviews) from a summary, so the work
goes on. On 2026-12-31, the owner read the Lean text as it was then (5e9c974) and found nothing wrong. Later changes in `formal/` aren't covered by that.

[docs/HANDOFF.md](docs/HANDOFF.md) has a work package for each of these, and says how to work on them.

**[Claims about what functions return](docs/design/CLAIMS.md)**, point 3 of what the JSON parser said. A design, tried by hand on six wrong programs and three right ones, and not built. It changes nothing in `formal/`. It also says why closed definitions and code that calls a `spec fn`, points 2 and 4, need designs of their own, and that the JSON parser is close to the limit for the formulas of a program.

## Later

Bit vectors and wrapping operators, multisets in specifications, abstract interpretation to infer simple
invariants, solver proofs rebuilt as certificates, resource bounds, structured concurrency.
