# A front end in Troth

Status: a proposal, 2026-12-29. Nothing here is implemented, and only its author has reviewed it. The question: which features are missing to
write lexer, parser, type checker and tree printer in Troth itself, with the ones in Rust as a second opinion? The experiments are in
[research/models/frontend](../../research/models/frontend). **Inference** marks a conclusion of mine that no measurement backs, and
sizes of things that don't exist are **estimates**.

## Recommendation

**Yes to a lexer and a parser, as a test of the language. No to the whole front end for now, and no if the aim is a compiler that has to be
trusted less.**

- **Hardly any feature is missing.** Arrays with indices replace strings, trees, maps and growable arrays, and that was less awkward than
  expected. Named constants and byte literals are worth adding first. Both are changes to the Rust front end only.
- **The prover is the bottleneck, not the language.** True claims about a parser fail when many of them are together, and memory grows
  with the whole program. Fix that first. It needs no change to the language, and every larger program gains from it.
- **Arrays of structs aren't needed for this.** They would be the most expensive item here, and make the text shorter but not the proofs.
- **It wouldn't make the trusted part smaller.** A second front end finds differences. A contract that says "this tree means what the text
  says" is out of reach. To trust the type checker less, prove it in Lean, as [decision 7](../decisions/0007-lowering-is-proved.md) suggests.

Line 42 of the [feature matrix](../../research/FEATURE_MATRIX.md) says "no self-hosting". A yes changes that line.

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

**An enum for all expressions is the wrong way.** I wrote one with the 24 variants and looked at it with `troth core`: 95 integers for each node, because
the variants don't share space. A plain node, `kind, a, b, c, from, to`, needs 6 to 8.

## What the experiments showed

Release build, Apple M3 Pro with other jobs on it, one run each. Time and peak memory are for all of `troth prove`.

| File | Lines, of these contracts | Obligations | Time | Memory | Proved, besides termination and no fault |
|---|---|---|---|---|---|
| `lexer.troth` | 189, 96 | 193 of 193 | 2.9 s | 81 MB | The tokens cover the input side by side, each is what its kind says, and no word, comment or symbol could be longer. An error is at a byte where no token starts |
| `parser.troth` | 312, 132 | 1900 of 1900 | 4.9 s | 648 MB | Expressions with 4 operators, minus and parentheses: each node is one that the grammar allows, with precedence, grouping to the left and exact positions |
| `names.troth` | 62, 18 | 60 of 60 | 0.3 s | 11 MB | The first word of a list that equals a range of the input, or that there is none |
| `typing.troth` | 79, 34 | 86 of 86 | 0.2 s | 21 MB | Each node has the type that its rule gives. One loop, no recursion, since children come first |
| `printer.troth` | 69, 22 | 144 of 144 | 0.2 s | 20 MB | Only that the output starts with `(` and ends with `)`, and that earlier bytes stay |

**The lexer agrees with the one in Rust.** Built with `troth build` and compared on 309 files of the repository and 2,000 random programs, each also
with one byte changed: 4,571 texts with the same kinds and positions, 897 of them the same error, none different. 47 had errors that this lexer
doesn't know. I had read the Rust lexer before, so the two aren't independent. As a check that a difference is seen: a no-break space between two tokens gives one, see [below](#found-on-the-way).

**Native speed is fine, with one exception.** The lexer takes 15 ms for 100,000 bytes. A parser without claims about the grammar takes 5 ms for 40,001
tokens. `parser.troth` takes 1,009 ms, and time grows with the square: its lemmas need the state before a change, so it keeps a copy, and
the next store copies whole arrays.

### What didn't work at first

1. **Many quantified facts at once.** With all claims in one `is_token`, the lexer stops at 117 of 118 with "gave up after too much work". One clause for each
   claim works. In the parser, each of ten claims about the grammar verified alone (826 obligations, about 1 s), and all together failed.
   The way out was a function for each claim that does nothing and has only a contract (`keep_lefts` and 11 more).
2. **Frames.** After a call, a caller knows about a `&mut` argument only what `ensures` says. So each function says for six arrays that old nodes stay.
3. **Branches that join** before the end of a function make one obligation about all paths. With `return` in each branch it verified.
4. **No code that only proofs need.** The lemmas and the copies are real code. That is what costs the time above.
5. **Every test is written twice**, as a condition in code and as a `spec fn`.
6. **A wrong contract hides others.** I once had a false clause in `ensures`. Its obligation failed, and everything that came after it was accepted, because it
   follows from something false. "1240 of 1241 accepted" meant nothing. Only a file that verifies as a whole counts.
7. **Samples don't help.** None of 300 random inputs satisfies the `requires` of a function that takes a parser, so there are no counterexamples.

The prover also found three real mistakes in my contracts, for example that `binary` has to promise that the next token doesn't bind more tightly.

### How it grows

A parser with positions only, copied within one file: 1,652 obligations take 189 MB, 3,304 take 312 MB and 6,608 take 634 MB. More arrays cost
too: 6 arrays 97 MB, 24 arrays 457 MB. So memory grows about linearly in functions and in arrays. For 145 functions that would be about 2 GB without claims
about the grammar, and more with them (inference). The limit is 4 GB.

A prototype in a throwaway copy of `crates/prover` first tries without the quantified facts about arrays that the goal doesn't
mention. About 70 lines, and the certificates stay valid for `trothck`. The parser without lemmas went from 1,275 to 1,286 of 1,287. Ten times the
limit on steps gave 1,283, in four times the time. The filter doesn't solve everything: the naive lexer still stopped at 117 of 118.

## Changes that need no new language

| Change | What | Size (estimate) | Trust |
|---|---|---|---|
| **Relevant facts first** | As in the prototype, then the search as it is today | `crates/prover` +100, tests +50 | None: `trothck` checks the certificate |
| **One function at a time** | `trothck` makes, prints and checks the obligations of one function, then drops them. `Prog.check` goes through functions instead of one list, with a proof that both accept the same | `formal/` +100 to 200 in `Check.lean` and `Main.lean`, Rust +100 | The theorem stays |
| **Drop calls that do nothing** | The native printer leaves out a call whose results nobody reads if the function is total and has no `&mut`, and then variables that nobody reads. Verified programs only | `native.rs` +50 to 100 | As the rest of native code: tested, not proved |

The third one makes **ghost code** unnecessary for now. A real `ghost let` would need a rule in `Source.lean` that code can't read ghost variables, and a proof that leaving
them out changes nothing: like the 86 lines of `Erasure.lean`, but for calls and variables, +300 to 500 in `formal/` (estimate). Rattle has `ghost` fields and
parameters that only clauses see ([analysis](../../research/RATTLE_ANALYSIS.md)).

## Features

For the scale, from the history of this repository: enums took +638 lines in `formal/` and +1,053 in Rust, `&mut a[i]` +800 and +198, making arrays +426 and
+186, the check of indices in contracts nothing and +255. Tests came on top.

### Named constants: first

```troth
const NAME: u8 = 4;
const PAIR: u8 = b'=' + 128;      // not in the first version: only a literal
```

- **Meaning:** none of its own. The type checker puts the literal in the place of the name, in code and in contracts. The source tree has only the number.
- **Lowering and `formal/`:** nothing.
- **Size (estimate):** Rust +120 in `lexer.rs`, `parser.rs`, `ast.rs` and `types.rs`, tests +60, and LANGUAGE_SPEC.md.
- **Left out:** expressions, arrays, structs. A variable with the name of a constant is an error, as row 7 of the matrix wants for patterns.
- **Alternative:** enums without fields as elements of arrays. Better to read, but it changes `Ty.arr` and the lowering.

### Byte literals: first

- **Syntax:** `b'a'`, and `\n \t \r \\ \' \0`. Another way to write the integer 97, with no type of its own. Also in contracts.
- **Lowering and `formal/`:** nothing. **Size (estimate):** `lexer.rs` +25, tests +30.
- **Left out:** strings. A table of all 28 keywords has about 140 bytes, and an array literal may have 200 elements. `b"fn"` as
  another way to write an array literal is +30 lines more, whenever somebody wants it.

### Several files: with the parser, if at all

- **Syntax:** `troth prove a.troth b.troth`. All files share one namespace, and their order doesn't matter.
- **Meaning, lowering and `formal/`:** nothing. The tree stays one list of functions. A position gets the number of its file.
- **Size (estimate):** Rust +200 in `diag.rs`, `main.rs`, `report.rs` and `parser.rs`, tests +60.
- **Left out:** `use`, visibility, checking a file alone. The wish behind modules is mostly less time and memory, and one function at a time gives that.

### Arrays of structs: not for this

A struct of arrays did the job in the experiments. If the [matching engine](../HANDOFF.md) wants them, this is the smallest design I see:

- **Syntax:** `[Node]`, `a[i]`, `a[i].from`, `a[i] = v`, `a[i].from = v`, `[v; n]` and `a.len()`, also in contracts. Elements are integers, booleans,
  and structs, tuples and enums of these, without arrays inside.
- **Meaning:** `Ty.arr` gets a type instead of a range, and `Val.arr` a list of values instead of integers. `Val` is then a nested inductive type, so
  every function and proof by recursion on it changes.
- **Lowering:** can be flattened: one core array for each leaf of the element type, so core and its proofs stay. This belongs in `trothck`, with a
  proof. A front end that does it would be trusted, which decisions 7 and 9 reject.
- **The hard part:** in the source there is one length. In core there are as many as leaves, and the obligations forget at loops and calls
  that they are equal. The lowering has to add that to every invariant, `requires` and `ensures`, and prove that it holds.
- **Size (estimate):** `formal/` +800 to 1,500 in `Source.lean`, all `Lower*.lean` and `Main.lean`, Rust +400, tests +400. More than any feature so far.
- **Left out:** `&mut a[i].from`, arrays in elements, elements without leaves (nothing would hold the length), and `permutation`.
- **What it buys:** one clause instead of six for "old nodes stay", but still six facts for the search (inference).

### Growable arrays: not needed

Tokens and nodes have a bound that is known at the start. The output of the printer doesn't. `printer.troth` takes a buffer and reports when it is
full, and the caller can try again with twice as much. A `push` in source and core is what step 2 of [EFFECTS.md](EFFECTS.md) needs for `Out`. If it
comes, let it come from there, once.

### Reading files: a wrapper for now

`main` takes its input from the command line. For the comparison, a Rust program passes the bytes, and 200,000 of them worked. A tool that people use needs
package C (step 1 of EFFECTS.md).

## Contracts

| | Claim | State |
|---|---|---|
| Lexer | No fault, terminates, no byte skipped, kinds correct, longest match | Proved in the experiment, and only one result is possible for tokens that aren't white space (inference) |
| Lexer | Values of integers, keywords | In reach: a loop invariant, and `names.troth` |
| Parser | No fault, terminates, positions in range, children before parents | Proved for expressions |
| Parser | Each node is allowed by the grammar, with precedence | Proved for expressions, one step down for each claim. That all steps together make it *the* tree of the text needs an induction, which I didn't do |
| Parser | An error only if there is no tree | **Out of reach**: needs "there is a derivation", so recursion in specifications |
| Type checker | Each node has a type by the rule for its operator | Proved for 5 operators. In reach for all without scopes. With scopes, types from the context and generic literals I don't know |
| Printer | Balanced output, no fault | In reach |
| Printer | The tree means what the text says | **Out of reach**: needs the meaning of both in a contract. This is the claim that trust depends on |

Recursive `spec fn`s would move the border, but they need unfolding in the search and a proof that they are well-defined. That is a design of its own.

The verdict about a front end in Troth also starts with the Rust front end, which prints the tree that `trothck` checks. And the program that runs comes from
`troth build`, which is tested, not proved.

## Stages

Each one is useful if nothing follows. Sizes are estimates.

| | Stage | Size | Useful alone because |
|---|---|---|---|
| 1 | Relevant facts first, one function at a time, drop calls that do nothing | Rust +300, `formal/` +100 to 200 | Every larger program needs it, the matching engine too |
| 2 | Constants and byte literals | Rust +150, tests +90 | Contracts get readable |
| 3 | The whole lexer, compared with Rust in the tests | Troth 300, Rust +150 | A second opinion, and a verified program that is larger than each of the examples |
| 4 | The whole parser, up to the syntax tree | Troth 1,500 to 2,500, Rust +300 for printing and comparing | It shows what a program of this size costs. The language gets a grammar that is checked |
| | **Stop and decide again** | | |
| 5 | Type checker and tree printer | Troth 5,000 to 8,000 | Only as a whole, and with the weakest contracts |

The numbers for Troth come from the experiments, where contracts took about half of the lines (inference). Before stage 5, compare it with a **type checker in Lean**
that runs on the syntax tree. That one would take 1,366 lines of Rust, and part of `tree.rs`, out of the trusted base, which stage 5 doesn't.

## Comparing the two front ends

- **Inputs:** every `.troth` file in the repository, programs from `gen.rs`, and both with bytes changed, removed or swapped. `gen.rs` makes only
  well-typed programs, so without changes it never tests an error.
- **Lexer:** kinds and positions. [compare/main.rs](../../research/models/frontend/compare/main.rs) does this already.
- **Parser:** both print the same plain list of nodes. Rust needs a printer for `ast.rs` for that.
- **Tree:** the text of `troth tree` byte for byte, and the table of positions, which that text doesn't contain.
- **Errors:** the code and the position, not the message. Decide first what counts as the first error if there are two.
- **Itself:** both front ends on the source of the one in Troth.
- **Independence:** write the Troth one from LANGUAGE_SPEC.md and not from the Rust. A translation has the same mistakes. Put a few mistakes into
  one of the two on purpose, and see whether the comparison finds them.

## Found on the way

LANGUAGE_SPEC.md doesn't settle these, so two front ends would differ:

- The Rust lexer accepts white space beyond ASCII between tokens, such as U+00A0 and U+3000. The document doesn't say what white space is.
- It accepts `1_000__` and `0x_ff`. The document says only that `_` may separate digits.

## What would change this

- The prover changes of stage 1 don't make the parser verify without lemmas. Then stage 4 costs much more than it says here.
- The aim is trust and not a test of the language. Then start with the type checker in Lean, and skip all of this.
- The matching engine needs arrays of structs. Then they exist, and the parser should use them.

## Not checked

- No statement, type, contract or `match` was parsed, and error messages weren't tried.
- The experiments ran once each, on a busy computer. The prototype was tried on two programs, not on the examples.
- What Rattle and Blood do for modules and arrays of structs. Our two analyses don't say, and I didn't open their sources.
