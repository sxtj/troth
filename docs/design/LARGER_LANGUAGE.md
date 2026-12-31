# Modules, generics and strings

Status: 2026-12-31. The first part, several files, is built since then ([decision 21](../decisions/0021-several-files-are-one-program.md)), and says what it does differently. The rest is a proposal that only its author has read, and each part of it needs the owner's yes. **Inference** marks a conclusion of mine that no source and no proof backs.
The next program about text is written since then, [the JSON parser](JSON.md). Text literals would have saved about 10 of its 872 lines, and generics one loop. [What it said](../../ROADMAP.md#what-the-json-parser-said) puts other things first.

## Recommendation

1. **Several files, one namespace: `troth prove a.troth b.troth`.** The only one of the three that something in this repository needs today. It changes nothing about the meaning, the lowering or the checker. **Built.**
2. **Text as a literal, `b"fn"`**, when somebody writes the next program about text. It is an array literal, and no new type.
3. **No generics now.** No function here exists twice for two types. If that changes: a copy for each type, made by the front end, and each copy proved on its own.
4. **Not at all, until something needs it:** namespaces, visibility, checking a file alone, packages, a type for strings.

## What the programs say

`python3 research/models/modules/twins.py` compares all 392 functions in the 21 programs of `examples/`, `benchmarks/programs/` and `frontend/`, and shows those that are the same except for names and types.

| What repeats | How often | What would help |
|---|---|---|
| The same function for another type | Once: `valid`, one line, in [buffer](../../examples/buffer.troth) and [stack](../../benchmarks/programs/stack.troth) | Generics |
| The same function in two files | Never. The lexer and the parser each have an `is_number` and mean different things by it | Several files |
| "For every token: `is_blank(..)`", and the same with another predicate | 20 lines in the lexer, 40 in the parser | Neither. A `spec fn` that takes a `spec fn`. The front end expands them anyway, so that would also stay out of the checker (inference) |
| Proofs about a program in another file | Three about the [matching engine](MATCHING_ENGINE.md), which tests put behind its text | Several files |
| Comparing bytes one by one, `src[a] == b'f' && src[a + 1] == b'n'` | 531 comparisons with a byte literal, most in the lexer | Text as a literal, also in contracts |

These programs are ours and small, and none is a library. A library of containers would want generics first. There is none, and nobody has asked for one.

## 1. Several files

**Built.** What came out differently: the line break between two files gives the end of each one a position of its own, and a name that ends in `.troth` is a file only up to the first argument that doesn't. The rest of this section is the design as it was.

```sh
troth prove examples/loops/matching.troth research/models/sums/one_text.troth
```

- **Meaning.** The files are one program. Order doesn't matter, as it doesn't inside of a file. A name that is defined twice is an error (`duplicate-name`), wherever the two are, so no file can replace what another one means.
- **What a proof says.** The same as today: `trothck` gets one tree, with the functions of all files.
- **Evidence.** The manifest has the name and the hash of the text. It would have a list of them. A reader has to be able to see that a file is missing: `troth prove a.troth` alone says `undefined-function`, or proves less, and the list says what was there.
- **Positions.** A `Span` is two numbers in one text. If the front end puts the files behind each other and keeps where each one starts, only printing has to know about files. A file has to end with its last token, so `parse` runs once for each file, or half a function in one file could go on in the next.
- **With approved contracts** ([design](CONTRACT_LOCK.md)): their file stays apart. It isn't part of the program, and a program can't name it.
- **Size (estimate).** 150 to 250 lines in `diag.rs`, `main.rs` and `report.rs`, and tests. Nothing in `formal/`, and nothing in the parser in Troth, which reads one text.

**Why not `use "text.troth";` in the program.** Then one file says what it needs, which is better to read than a command. But then the text of a program decides which files a tool opens, and an error message shows a line of them. So it needs rules for paths. It can come later, on top, without changing what several files mean.

**Why no namespaces.** What they buy is two functions with the same name, and hiding one. Neither is missing. A caller only knows the contract of a function already, whatever file it is in. A `spec fn` is different: the front end expands it, so a proof about a caller always sees what is inside. Hiding that would take a function without a meaning in core.

**Why not check a file alone.** It would save time, and that isn't where time goes: the [parser](../../frontend/README.md), 89 functions, takes 7 s, and a cache was [not worth it](PROOF_CACHE.md) for the examples. Certificates are for one function's obligations, but the theorem is about a whole program. Two halves would need a theorem that puts them together.

## 2. Text as a literal

- **Syntax.** `b"fn"` for `[b'f', b'n']`, with the escapes of byte literals. Only ASCII, as those.
- **In code** it is another way to write an array literal: the lexer, the parser and the limit for literals. The parser in Troth has to learn it too, because a test compares both.
- **In contracts** there are no array literals. What would be useful there is `src[a..b] == b"fn"`, which the front end could write as a length and one comparison for each byte. That is a notation for a formula that exists, but a slice that is only allowed there is one more rule to learn.
- **No type for strings.** `[u8]` holds text, and contracts can say what it means, as the [lexer](../../frontend/lexer.troth) and the [matching engine](SUMS.md) show. "Is valid UTF-8" would be a `spec fn` over an array of states, not something for the compiler.

## 3. Generics

```troth
fn insert_at<T>(a: &mut [T], n: u64, p: u64, x: T)
```

| | A copy for each type | Checked once for all types |
|---|---|---|
| Where | The front end. The tree has `insert_at` for `Order` and for `Trade` | `Ty` in `Source.lean` gets a variable, and `Val` something for it |
| What is proved | Each copy, with its own obligations. A type that nobody uses it with is not proved, and `troth` has to say so | For every type |
| Trust | The front end chooses the copies, as it chooses the tree today. Evidence shows the copies | None more |
| Time | Grows with the number of copies | One proof |
| Cost in `formal/` | None | An array of structs is lowered to one array for each field. For an unknown type, nobody knows how many there are, so today's lowering doesn't work for it (inference). Core would need values without a known shape |

[Rattle](../../research/RATTLE_ANALYSIS.md) verifies a generic function once, and may still compile it for each type. That is the better end, and it costs a new core here. Copies are what can be had for little.

**A trap with copies.** A contract with `==` on `T` means something else for each type, and `permutation` isn't found for elements with most enums ([limitations](../../KNOWN_LIMITATIONS.md)). So a function can verify for one type and not for another, and the message has to name the type.

**Before building it:** two real functions that differ only in a type. `twins.py` finds them.

## Open

- Whether a proof about a program, such as `one_text.troth`, should be marked as such, so that nobody thinks that it is part of it. In [Rattle](../../research/FEATURE_MATRIX.md), specifications, proofs and code are in different folders.

## What was read

Our analyses of [Rattle](../../research/RATTLE_ANALYSIS.md) and [Blood](../../research/BLOOD_ANALYSIS.md), and the parts about generics and packages in their guides (`R:rattle/docs/GUIDE.md`, `B:docs/guide/packages.md`, `B:docs/guide/language.md`, `B:docs/style.md`, pinned in [PINS.md](../../research/PINS.md)). Blood has no imports:
a file says its namespace, and names are written out. Its functions are generic with bounds. No paper was read for this page.
