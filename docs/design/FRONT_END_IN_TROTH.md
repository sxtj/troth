# A front end in Troth

Status: a proposal of 2026-12-29. **Stages 1 to 4 are built since 2026-12-30**, lexer and parser are in [frontend/](../../frontend/README.md), and
the owner decides about the rest: see [what came out](#what-came-out) and [the decision](#the-decision-about-the-rest). The sections after these two are
the proposal as it was, with notes where it was wrong. The question: which features are missing to write lexer, parser, type checker and tree printer in
Troth itself, with the ones in Rust as a second opinion? The experiments are in
[research/models/frontend](../../research/models/frontend). **Inference** marks a conclusion of mine that no measurement backs,
and sizes of things that don't exist are **estimates**.

## What came out

| Stage | Estimate | Built |
|---|---|---|
| 1 Prover, memory, native code without proofs | Rust +300 | Rust +900: the search +560, the rest is memory and native code. The search took three tries |
| 2 Constants and byte literals | Rust +150 | Rust +90 |
| 3 The lexer | Troth 300 | Troth 501 |
| 4 The parser | Troth 1,500 to 2,500, Rust +300 for comparing | Troth 2,244, Rust +750 for comparing both |

- **The language was enough.** Nothing was added after constants and byte literals. Parallel arrays, a number for each node and a measure for the
  recursion did it.
- **The parser proves something else than planned, and more cheaply.** The plan was that each function says which nodes it made. Instead, the functions that read only
  promise that they return, have no fault and stay within the room for nodes. In the end, `main` checks each node against the rules of the grammar, and the contract is
  what that check found. The proof is then about 270 lines of rules and 830 of checks, and not about 950 lines of parsing. The check takes about a tenth of the
  time of the parser. If the parser made a tree that breaks one of these rules, the result would be error 9 and not that tree.
- **It needs no lemmas and no ghost code**, because the search compares a claim about all elements with the facts that say the same about another range or another version of the array.
- **Both agree with the Rust** on 47,114 texts, 9,119 of them without an error ([test](../../crates/troth/tests/frontend.rs)). Of 28 bugs planted in the two programs,
  the test or the proof noticed each ([table](../../research/reviews/frontend/README.md)).
- **A contract needs a reviewer.** The first one allowed a parser that ignores the last token, and four other wrong ones ([review](../../research/reviews/parser/README.md)). The wrong trees of three of them are refused with error 9 now. Still allowed are nodes that
  belong to nothing, and a parser that refuses a right text. To rule out the second one takes recursion in specifications.
- **Cost.** `troth prove` takes 7 s for the 11,701 obligations of the parser. `trothck` prints them as 18 MB of text, which go through a file. (It was 13 s and 697 MB until [obligations shared](../../research/LOG.md#22-what-makes-large-proofs-slow) what they know.) Native, for a text of 1.1 MB, the lexer takes 8 ms
  and the parser 28 ms. The Rust takes 22 and 16 ms, but it also makes strings and numbers from the tokens, so this says only that the speed is fine.
- **What it found in the rest of the project:** no bug in the Rust front end. LANGUAGE_SPEC.md didn't say what a level of nesting is, which of two errors comes first, and that a statement which starts with `if` or `match` ends with it. The limit on
  the size of contracts counted a field of a variable as the whole struct, which the parser reached.

## The decision about the rest

Left are the type checker and the printer of the tree, `types.rs` and `tree.rs`: 2,500 lines of Rust. The lexer and the parser took 3.5 times as many lines in Troth as in Rust. There
are three ways on. Numbers are estimates from that ratio, or from the size of what exists.

| | Type checker in Troth | Type checker in Lean, in `trothck` | Stop here |
|---|---|---|---|
| Size | 7,000 to 9,000 lines of Troth | 1,500 to 2,500 lines of Lean, Rust +200 to print the syntax tree | |
| What has to be trusted | As today: the compiler still uses the one in Rust | 2,500 lines of Rust go. **1,500 to 2,500 lines of Lean come**, as part of the definition of the language, and the 200 lines that print the syntax tree. The gain is one definition of the types, next to that of the meaning and in the language of the proofs, and theorems about it become possible. It isn't a small number of lines to trust. The lexer and the parser in Rust stay trusted, 800 lines | As today |
| What a contract can say | Each node has the type that its rule gives. Not that the tree means what the text says | Nothing has to be proved, but somebody has to read it, and no person who knows Lean has read the definitions that exist | |
| `troth prove` | Perhaps 1 to 2 minutes and 2 GB for it alone (inference) | Slower by little: the same steps in Lean (inference) | |
| Risk | Scopes, types from the context and literals without a type haven't been tried in a contract | Messages and positions have to come out of Lean, or the Rust stays for them | |
| Good for | A language that compiles itself, one day | The gap that [KNOWN_LIMITATIONS](../../KNOWN_LIMITATIONS.md) names first: the front end isn't proved | The [matching engine](../HANDOFF.md), sooner |

**Recommendation: not the type checker in Troth.** The parser has shown what a program of this size costs and that the language carries it. Three times as much of the same would
show little more, and nobody would have to trust less. If the aim is trust, do the one in Lean, together with a person who reads it. If the aim is a better language, write the matching engine, which needs
other things than a compiler does. I would write the matching engine first, because the one in Lean is worth most once somebody can read it. A compiler in Troth stays possible: what is missing for it is size and time, not a feature.


## Recommendation of 2026-12-29

**Yes to a lexer and a parser, as a test of the language. No to the whole front end for now, and no if the aim is a compiler
that has to be trusted less.**

- **Hardly any feature is missing.** Arrays with indices replace strings, trees, maps and growable arrays, and that was less
  awkward than expected. Named constants and byte literals are worth adding first. Both are changes to the Rust front end only.
- **The prover is the bottleneck, not the language.** True claims about a parser fail when many of them are together, and memory
  grows with the whole program. Work on that first. It changes neither the language nor the proofs, and every larger program
  gains from it.
- **Arrays of structs aren't needed for this.** They would be the most expensive item here, and make the text shorter but not
  the proofs.
- **It wouldn't make the trusted part smaller.** A second front end finds differences. A contract that says "this tree means
  what the text says" is out of reach. To trust the type checker less, prove it in Lean, as [decision
  7](../decisions/0007-lowering-is-proved.md) suggests.

## What the Rust front end uses

`lexer.rs`, `parser.rs`, `ast.rs`, `types.rs` and `tree.rs`: 3,393 lines, 145 functions. Counted with `grep`, so roughly.

| In Rust | Uses | In today's Troth | Missing? |
|---|---|---|---|
| Strings: literals, `format!`, `String` | 438, 67, 20 | A name is a range in the input. A message is a code and a position, and the Rust driver has the text | No. Byte literals help |
| `Vec`, `push`, `collect` | 180, 66, 41 | An array as long as the input, and a counter. There are at most as many tokens as bytes, and as many nodes as tokens | No |
| `Box` | 54 | Parallel arrays. A child is an index, smaller than that of its parent, which is also the measure for recursion | No |
| `HashMap`, `HashSet` | 3 | A search through ranges, proved in `names.troth` | No |
| `?` | 375 | `match f() { R::Ok(x) => x, R::Error(e) => { return R::Error(e); } }` | No, but long |
| Recursion | Most of the parser, type checker and printer | Exists, also mutual, with a measure | No |
| Large types | `ExprKind` has 24 variants | See below | No |
| Closures, generic functions | 204, 13 | Loops, and one function for each type | No, but more text |
| `i128`, for literals | 23 | Integers have 64 bits. Keep the digits as a range, or use two `u64` | No |
| Several files | 5 | One file | Only for comfort |
| Named constants | Enums do this in Rust | Bare numbers: an enum can't be an element of an array | **Yes** |

**An enum for all expressions is the wrong way.** I wrote one with the 24 variants and looked at it with `troth core`: 95
integers for each node, because the variants don't share space. A plain node, `kind, a, b, c, from, to`, needs 6 to 8.

## What the experiments showed

Release build, Apple M3 Pro with other jobs on it, one run each. Time and memory are for all of `troth prove`. `tools/limit.py`
samples the memory, so the true peak is a bit higher.

| File | Lines, of these contracts | Obligations | Time | Memory | Proved, besides termination and no fault |
|---|---|---|---|---|---|
| `lexer.troth` | 191, 96 | 193 of 193 | 3.0 s | 84 MB | The tokens cover the input side by side, each is what its kind says, and no word, comment or symbol could be longer. An error is at a byte where no token starts. This version didn't exclude a false error, the one in `examples/` does |
| `parser.troth` | 320, 136 | 1984 of 1984 | 6.5 s | 707 MB | Expressions with 4 operators, minus and parentheses: each node is one that the grammar allows, with precedence, grouping to the left and exact positions |
| `names.troth` | 62, 18 | 60 of 60 | 0.3 s | 11 MB | The first word of a list that equals a range of the input, or that there is none |
| `typing.troth` | 79, 34 | 86 of 86 | 0.2 s | 21 MB | Each node has the type that its rule gives. One loop, no recursion, since children come first |
| `printer.troth` | 69, 22 | 144 of 144 | 0.2 s | 20 MB | Only that the output starts with `(` and ends with `)`, and that earlier bytes stay |

**The lexer agrees with the one in Rust.** Built with `troth build` and compared on 311 files of the repository and 2,000 random
programs, each also with one byte changed: 4,575 texts with the same kinds and positions, 900 of them the same error, none
different. 47 had errors that this lexer doesn't know. I had read the Rust lexer before, so the two aren't independent. As a
check that a difference is seen: a no-break space between two tokens gives one, see [below](#found-on-the-way).

**Native speed is fine, with one exception.** The lexer takes 15 ms for 100,000 bytes. A parser without claims about the grammar
takes 5 ms for 40,001 tokens. `parser.troth` takes 1,001 ms, and time grows with the square: its lemmas need the state before a
change, so it keeps a copy, and the next store copies whole arrays. All this is from before native arrays became plain
`Vec`s ([decision 15](../decisions/0015-native-code-through-rust.md)), and `parser.troth` wasn't measured again.

### What didn't work at first

1. **Many quantified facts at once.** With all claims in one `is_token`, the lexer stops at 117 of 118 with "gave up after too
   much work". One clause for each claim works. In the parser, each of ten claims about the grammar verified alone (826
   obligations, about 1 s), and all together failed. The way out was a function for each claim that does nothing and has only a
   contract (`keep_lefts` and 12 more).
2. **Frames.** After a call, a caller knows about a `&mut` argument only what `ensures` says. So each function says for six
   arrays that old nodes stay.
3. **Branches that join** before the end of a function make one obligation about all paths. With `return` in each branch it
   verified.
4. **No code that only proofs need.** The lemmas and the copies are real code. That is what costs the time above.
5. **Every test is written twice**, as a condition in code and as a `spec fn`.
6. **A wrong contract hides others.** I once had a false clause in `ensures`. Its obligation failed, and everything that came
   after it was accepted, because it follows from something false. "1240 of 1241 accepted" meant nothing. Only a file that
   verifies as a whole counts.
7. **Samples didn't help** at first. (Since then they also come from [runs](../../research/LOG.md#21-where-do-samples-come-from-that-satisfy-a-special-contract), and 4 of 89 functions are left without one.) None of 300 random inputs satisfies the `requires` of a function that takes a parser, so there are no
   counterexamples.

The prover also found three real mistakes in my contracts, for example that `binary` has to promise that the next token doesn't
bind more tightly. It can't find a claim that is missing. The comments on a draft showed that the parser could make nodes of a
kind that doesn't exist, because every claim began with "if the kind is": such a parser verified, until I added a claim. `troth
mutate` is for this. Of 510 small changes to the lexer, a run refuted 165, and 20 still meet the contract: 11 change where white
space ends, and 9 change nothing. About the other 325 it couldn't say anything.

### How it grows

The four functions of a parser with one claim about the grammar, copied within one file: 2 copies take 189 MB, 4 take 312 MB and
8 take 634 MB. More arrays cost too: 6 arrays 97 MB, 24 arrays 457 MB. So memory grows about linearly in functions and in
arrays. For 145 functions that would be about 3 GB, and more with all claims (inference). The limit is 4 GB.

**The memory is in `troth`, not in the checker.** For `parser.troth`, `trothck` makes the obligations in 0.5 s and checks all
certificates in 0.1 s, each with 53 MB. But it prints them as 94 MB of text, and `troth` reads all of them before the search
starts: 800 MB at its peak.

A prototype in a throwaway copy of `crates/prover` first tries without the quantified facts about arrays that the goal doesn't
mention. About 70 lines, and the certificates stay valid for `trothck`. For `parser.troth` without the lemmas, their calls and
the copies, 14 failures of 1,141 became one. Ten times the limit on steps took an earlier version from 12 failures to 4, in four
times the time. **The filter helps a lot, but it isn't enough:** none of the five versions of the parser without lemmas that I
tried verified as a whole, and the naive lexer still stopped at 117 of 118.

## Changes that need no new language

| Change | What | Size (estimate) | Trust |
|---|---|---|---|
| **Relevant facts first** | As in the prototype, then the search as it is today | `crates/prover` +100, tests +50 | None: `trothck` checks the certificate |
| **A few obligations at a time** | `troth` reads, searches and drops them in groups, and keeps only what a report needs. Today `Checker::obligations` returns all of them | Rust +100 in `checker.rs`, `verify.rs` and `report.rs`, `formal/` nothing | None: `trothck check` still judges the whole program at once |
| **Drop calls that do nothing** | The native printer leaves out a call whose results nobody reads if the function is total and has no `&mut`, and then variables that nobody reads. Verified programs only | `native.rs` +50 to 100 | As the rest of native code: tested, not proved |

The third one should make **ghost code** unnecessary for now (inference, not tried). A real `ghost let` would need a rule in
`Source.lean` that code can't read ghost variables, and a proof that leaving them out changes nothing: like the 86 lines of
`Erasure.lean`, but for calls and variables, +300 to 500 in `formal/` (estimate). Rattle has `ghost` fields and parameters that
only clauses see ([analysis](../../research/RATTLE_ANALYSIS.md)).

## Features

For the scale, from the history of this repository: enums took +638 lines in `formal/` and +1,053 in Rust, `&mut a[i]` +800 and
+198, making arrays +426 and +186, the check of indices in contracts nothing and +255. Tests came on top.

### Named constants: first

```troth
const NAME: u8 = 4;
```

- **Meaning:** none of its own. The type checker puts the literal in the place of the name, in code and in contracts. The source
  tree has only the number.
- **Lowering and `formal/`:** nothing.
- **Size (estimate):** Rust +120 in `lexer.rs`, `parser.rs`, `ast.rs` and `types.rs`, tests +60, and LANGUAGE_SPEC.md.
- **Left out:** expressions, arrays, structs. A variable with the name of a constant is an error, as row 7 of the matrix wants
  for patterns.
- **Alternative:** enums without fields as elements of arrays. Better to read, but it changes `Ty.arr` and the lowering.

### Byte literals: first

- **Syntax:** `b'a'`, and `\n \t \r \\ \' \0`. Another way to write the integer 97, with no type of its own. Also in contracts.
- **Lowering and `formal/`:** nothing. **Size (estimate):** `lexer.rs` +25, tests +30.
- **Left out:** strings. A table of all 28 keywords has about 140 bytes, and an array literal may have 200 elements. `b"fn"` as
  another way to write an array literal is +30 lines more, whenever somebody wants it.

### Several files: with the parser, if at all

Built since, for proofs that belong to a program ([decision 21](../decisions/0021-several-files-are-one-program.md)). This is what the plan said:

- **Syntax:** `troth prove a.troth b.troth`. All files share one namespace, and their order doesn't matter.
- **Meaning, lowering and `formal/`:** nothing. The tree stays one list of functions. A position gets the number of its file.
- **Size (estimate):** Rust +200 in `diag.rs`, `main.rs`, `report.rs` and `parser.rs`, tests +60.
- **Left out:** `use`, visibility, checking a file alone. The wish behind modules is mostly less time and memory, and that has a
  simpler answer above.

### Arrays of structs: not for this

A struct of arrays did the job in the experiments. If the [matching engine](../HANDOFF.md) wants them, this is the smallest
design I see:

- **Syntax:** `[Node]`, `a[i]`, `a[i].from`, `a[i] = v`, `a[i].from = v`, `[v; n]` and `a.len()`, also in contracts. Elements
  are integers, booleans, and structs, tuples and enums of these, without arrays inside.
- **Meaning:** `Ty.arr` gets a type instead of a range, and `Val.arr` a list of values instead of integers. `Val` is then a
  nested inductive type, so every function and proof by recursion on it changes.
- **Lowering:** can be flattened: one core array for each leaf of the element type, so core and its proofs stay. This belongs in
  `trothck`, with a proof. A front end that does it would be trusted, which decisions 7 and 9 reject.
- **The hard part:** in the source there is one length. In core there are as many as leaves, and the obligations forget at loops
  and calls that they are equal. The lowering has to add that to every invariant, `requires` and `ensures`, and prove that it
  holds.
- **Size (estimate):** `formal/` +800 to 1,500 in `Source.lean`, all `Lower*.lean` and `Main.lean`, Rust +400, tests +400. More
  than any feature so far.
- **Left out:** `&mut a[i].from`, arrays in elements, elements without leaves (nothing would hold the length), and `permutation`.
- **What it buys:** one clause instead of six for "old nodes stay", but still six facts for the search (inference).

### Growable arrays: not needed

Tokens and nodes have a bound that is known at the start. The output of the printer doesn't. `printer.troth` takes a buffer and
reports when it is full, and the caller can try again with twice as much. A `push` in source and core is what step 2 of
[EFFECTS.md](EFFECTS.md) needs for `Out`. If it comes, let it come from there, once.

### Reading files: a wrapper for now

`main` takes its input from the command line. For the comparison, a Rust program passes the bytes, and 200,000 of them worked. A
tool that people use needs `start` and `step` ([decision 16](../decisions/0016-programs-that-run-in-a-loop.md)), which came after this was written.

## Contracts

| | Claim | State |
|---|---|---|
| Lexer | No fault, terminates, no byte skipped, kinds correct, longest match | Proved |
| Lexer | An error only if there is one | Proved since: tokens cover everything before the error |
| Lexer | Values of integers, keywords | Keywords proved since. Values aren't computed: the parser doesn't need them |
| Parser | No fault, terminates, positions in range, children before parents | Proved |
| Parser | Each node is allowed by the grammar, with precedence | Proved for the whole grammar, one step down for each node. That the steps together make a derivation needs an induction, which nobody did. That there is no other tree isn't proved. A reviewer's list of all trees for 2,131 short texts shows others only for struct literals in conditions |
| Parser | An error only if there is no tree | **Out of reach**: needs "there is a derivation", so recursion in specifications |
| Type checker | Each node has a type by the rule for its operator | Proved for 5 operators. In reach for all without scopes (inference). With scopes, types from the context and generic literals I don't know |
| Printer | Balanced output, no fault | No fault is proved in the experiment. Balance is in reach (inference) |
| Printer | The tree means what the text says | **Out of reach**: needs the meaning of both in a contract. This is the claim that trust depends on |

Recursive `spec fn`s would move the border, but they need unfolding in the search and a proof that they are well-defined. That
is a design of its own.

The verdict about a front end in Troth also starts with the Rust front end, which prints the tree that `trothck` checks. And the
program that runs comes from `troth build`, which is tested, not proved.

## Stages

Each one is useful if nothing follows. Sizes are estimates.

| | Stage | Size | Useful alone because |
|---|---|---|---|
| 1 | Relevant facts first, a few obligations at a time, drop calls that do nothing | Rust +300, tests +100 | Every larger program needs it, the matching engine too |
| 2 | Constants and byte literals | Rust +150, tests +90 | Contracts get readable |
| 3 | The whole lexer, compared with Rust in the tests | Troth 300, Rust +150 | A second opinion, and a verified program that is larger than each of the examples |
| 4 | The whole parser, up to the syntax tree | Troth 1,500 to 2,500, Rust +300 for printing and comparing | It shows what a program of this size costs. The language gets a grammar that is checked |
| | **Stop and decide again** | | |
| 5 | Type checker and tree printer | Troth 5,000 to 8,000 | Only as a whole, and with the weakest contracts |

The numbers for Troth came from the experiments, where contracts and lemmas took more than half of the lines (inference). Before
stage 5, compare it with a **type checker in Lean** that runs on the syntax tree. That one would take 1,366 lines of Rust, and
part of `tree.rs`, out of the trusted base, which stage 5 doesn't.

## Comparing the two front ends

- **Inputs:** every `.troth` file in the repository, programs from `gen.rs`, and both with bytes changed, removed or swapped.
  `gen.rs` makes only well-typed programs, so without changes it never tests an error.
[tests/frontend.rs](../../crates/troth/tests/frontend.rs) does this for the lexer and the parser.

- **Lexer:** kinds and positions.
- **Parser:** both print the same plain list of nodes. Rust needs a printer for `ast.rs` for that.
- **Tree:** the text of `troth tree` byte for byte, and the table of positions, which that text doesn't contain.
- **Errors:** the code and the position, not the message. Decide first what counts as the first error if there are two.
- **Itself:** both front ends on the source of the one in Troth.
- **Independence:** write the Troth one from LANGUAGE_SPEC.md and not from the Rust. A translation has the same mistakes. Put a
  few mistakes into one of the two on purpose, and see whether the comparison finds them.

## Found on the way

LANGUAGE_SPEC.md didn't settle these, so two front ends would have differed. It does now, and white space beyond ASCII is an error:

- The Rust lexer accepts white space beyond ASCII between tokens, such as U+00A0 and U+3000. The document doesn't say what white
  space is.
- It accepts `1_000__` and `0x_ff`. The document says only that `_` may separate digits.

## What would change this

- The search can't be made to do without lemmas. The prototype didn't get there. (It can: the parser has none.)
- The aim is trust and not a test of the language. Then start with the type checker in Lean, and skip all of this.
- The matching engine needs arrays of structs. Then they exist, and the parser should use them.

## Not checked at the time

- No statement, type, contract or `match` was parsed, and error messages weren't tried. The parser was never compared with the
  one in Rust, and its examples only look at the number of the root.
- The experiments ran once each, on a busy computer. The prototype was tried on two programs, not on the examples.
- What Rattle and Blood do for modules and arrays of structs. Our two analyses don't say, and I didn't open their sources.
