# Review of the front end in Troth, constants, the proof search and the native pass

Reviewed at commit 2ef90b8, by somebody who hadn't seen the project before. "Tested" means that programs were run; nothing here is proved.
"Observed" means that I ran it, "inferred" that I only read it. No result says that `trothck` accepts something false.

The expected results of part 1 were written from LANGUAGE_SPEC.md before the lexers and parsers were opened (`cases.py`, hash in `cases.sha256`).

## What became of the findings

By whoever wrote the code, on 2026-12-30:

1. The contract says more now. All five versions still verify, because `main` checks the tree whatever the parser did, but `last`, `parts` and `branch` give error 9 where they gave a wrong tree. What they did wrong is in the contract, and so is that an arm without a block needs a comma. `trees.py` compares now what `all_fit` accepts with the three rules of its
   function `broken`: over 1,955 trees of 2,131 texts, `all_fit` accepts exactly those that break none of them except for struct literals in conditions. With one number changed, only what stands in node 0 can be
   anything (`loose.py`). `orphans` and `nothing` are still possible, and the comments and `frontend/README.md` say so.
2. LANGUAGE_SPEC.md has the rule now.
3. Fixed as suggested. 16 facts take 1 ms, and with 5,000 variables 1.2 s. `sameobs.py` shows it, and no test in `cargo test` does.
4. Not changed. Of the five in `lost/`, one is proved with the default limit, after 6 s. With 3,000,000 steps, 6 of the first 1,200 claims are lost.
5. LANGUAGE_SPEC.md says now that all three are accepted.
6. LANGUAGE_SPEC.md says now that the names of types are taken, what the bounds of a quantifier can't contain, and what "directly" means for struct literals. The others stay as they are.
7. Not changed. [KNOWN_LIMITATIONS.md](../../../KNOWN_LIMITATIONS.md) has the likely cause: a function that borrows an array instead of owning it.

## Findings

### 1. The contract of `frontend/parser.troth` allows wrong trees (observed)

`frontend/README.md` says "every token belongs to one place" and "its parts are earlier nodes". The contract of `main` says less. I changed the
parser in five ways, left the contract alone, and `troth prove` verifies all five:

| Version | What it does wrong | Obligations |
|---|---|---|
| `branch` | The last `if` or `match` of a block is a statement and never the block's value. Input: `fn f() { if c { 1 } else { 2 } }` | 11,596 of 11,596 |
| `last` | The last token isn't looked at. `[64,4,40,41,123,125,125]`, which is `fn f() { } }` without an end, gets a tree. The original gives error 8 | 11,520 of 11,520 |
| `orphans` | The name of the first function also gets a node "variable" that belongs to no other node | all 11,609 |
| `parts` | A literal gets the children 18446744073709551615, 1 and 2. They should be 0 | all 11,603 |
| `nothing` | Every text gets error 8 at token 0 | all 11,686 |

The test `crates/troth/tests/frontend.rs` still passes with `parts`, `orphans` and `last`. It fails with `branch`. I didn't run it with `nothing`.

The header of `parser.troth` says "Only tested: that there is no other tree", which covers `branch` in general terms. The README and the comment before the grammar
don't mention that case.

Two more freedoms are already disclosed: a struct literal where `{` must start a block (the comment before the grammar), and a missing comma after an arm without a block (at `is_row`). Together
with `if`/`match`, they give 68 of 2,577 short texts several trees, and 13 texts with a `syntax` error a tree, such as
`fn f() { let z = match e { E::A => 1 E::B => 2 }; }`.

The rules are also looser than the grammar in LANGUAGE_SPEC.md: any expression after `&mut` or as the target of an assignment, `if` without `else` as a value, and `==>`, quantifiers and `old`
in code (inferred). The parser in Rust is as loose in these, and the type checker has to refuse them. The comment could say so.

What the document should say or the contract should add:

- `branch`: the comment before the grammar lists what isn't said: which `{` starts a block, and how high a tree may be. This belongs there too, or into
  the contract: a statement or value that starts with `if` or `match` is that whole `if` or `match`, and before `}` it is the value.
- `last`: `is_file` can say `kind[t] == END`. `main` could also require it, but then the caller has to know it.
- `orphans`: either each node except the last is a child exactly once, or the words are "every token of a node belongs to a child or stands there".
- `parts`: each rule can say `b == 0` and `c == 0` for the fields that its operator doesn't use.
- `nothing`: the README does say that errors aren't proved. It doesn't say clearly that a correct text may be refused.

Clauses that are true for a trivial reason: "an error is at a token" always holds for `at == 0`, and the end counts as a token.

Repeat: `python3 out/planted.py out/planted`, `sh out/planted.sh`, `sh out/planted-test.sh`.

### 2. The document lacks the rule for `if` and `match` at the start of a statement (observed)

Both front ends agree with each other here, and differ from the grammar in LANGUAGE_SPEC.md:

- `fn f(c: bool) -> bool { if c { 1 } else { 2 } == 1 }` is derivable, as a comparison that is the value of the block. Both report `syntax`.
  The same goes for `match e { .. } + 1`.
- `if c { 1 } else { 2 } - 1` as the value of a block is read as a statement and then `-1`. The error is `type-mismatch`: expected (), found i64.

The rule that both use is a good one (a statement that starts with `if` or `match` ends with its last `}`), but it isn't written down.

### 3. `same.rs` tries every subset of the facts that look like the claim (observed; the reason is inferred)

Take N facts `forall k in lo_i..hi_i: claim`, nothing known about the bounds, and the goal `forall k in 0..n: claim`. It can't be proved. Time with the
default limit, against 474b87d:

| N | Variables in the claim | 474b87d | This commit |
|---|---|---|---|
| 8 | few | 0 ms | 11 ms |
| 12 | few | 0 ms | 209 ms |
| 16 | few | 0 ms | 472 ms |
| 100 | few | 3 ms | 382 ms |
| 16 | 1,000 | 66 ms | 3.0 s |
| 16 | 5,000 | 424 ms | 10.5 s |

The answer is the same, and only the step budget ends the work. A step also costs more if the claim is larger.

The reason: if `with` finds no proof with fact i, `without` has already tried all later facts with one more assumption. `find_map` then goes on with
the same later facts and knows less, so that can't succeed. It could stop there.

Repeat: `python3 out/sameobs.py out/work`, then `out/hand.py 100000000 60` on the `subsets-*` files.

### 4. A few odd obligations aren't proved any more (observed)

Random claims about all elements among 10 to 40 random facts about the same arrays: with 3,000,000 steps, 13 of 2,400 are proved by 474b87d and not by
this commit, and none the other way round. I repeated the first six with the default limit: four still fail, after 10 to 14 s, where 474b87d needs about
0.1 s. They are in `lost/`. `lost/467-small.obs` has six facts, is lost with 10,000,000 steps, and takes 5.9 s instead of 0.1 s with the default limit.

Its proof seems to need a fact that looks like the claim at another index than the claim's own (inferred). 474b87d had a search with only such facts, which 810dfbf removed.
The facts of 861 contradict each other: both versions refute them alone in 0.4 s, but this commit doesn't find that when it has the real goal. For 187, 467 and 795 neither version finds a
contradiction with the default limit.

I found no natural claim that is lost: see "What held". So this may well be a fair price.

### 5. Both front ends accept more than the document's grammar (observed)

- Places in parentheses: `(x) = 1;`, `(a)[0] = 1;`, `(s).x = 1;`, `(s.a)[0] = 1;`, `f(&mut (x));`. `place` has no parentheses.
- An `if` without `else` as an expression: `let y = if c { };`, `return if c { };`, `if c { x = 1; };`.
- `permutation(a, b,)` with a comma at the end.

### 6. Small things that the document doesn't settle (observed)

- `fn i64() { }` and `struct bool { }` are `duplicate-name`. The document doesn't say that the names of types are taken. `let i64 = 1;` is accepted.
- `f(&mut a[0][1])` gives `not-an-array` and `f(&mut a[0].x)` gives `no-such-field`, not one of the `mut-..` codes.
- A byte order mark at the start is `unexpected-character`.
- `a.00`, `a.0x0`, `a.1_` and `let (a) = t;` are `syntax`.
- The bounds of a quantifier may contain `||` but not `==>`.
- A struct literal inside brackets, arguments or blocks of a condition is accepted. The document only says "directly".
- `a.18446744073709551616`: the tree in Rust has component 18446744073709551615, the tree in Troth keeps the token. Programs with it are rejected later. This is the only
  difference between the two front ends that I found.

### 7. Leaving out statements can hold slightly more memory at once (observed)

In 27 of 3,033 runs the program with the pass holds more bytes at once than without it, for example 160 instead of 104, and 56 bytes more at most in the cases that the
script prints. No run allocates more in all. I didn't look for the cause, or for a program in which the difference grows with the input.

## What held

**Part 1, texts.** 641 texts, of which 607 have an expected result, 147 with a tree. The two front ends agree on all but the one in finding 6. 19 kinds of
nesting at the limit of 200 give the same in both. I had miscounted two of them, and the document is right. 77 programs about `&mut`: codes as documented, except the
two in finding 6. 1,878 random texts from the document's grammar are all accepted with equal trees. 8,696 texts with one to three changed tokens: grammar and parsers agree,
where my grammar is a little looser in four places that `grammar.py` lists.

**Part 2, trees.** Of 402,375 real trees with one number changed, the contract accepts 53,263, and all of these differ only in node 0 or in fields that the operator doesn't
use. For 2,577 short texts I enumerated all trees by the rules: the parser's tree is always among them, and with the rules for `if`/`match`, struct literals and
the comma after an arm there is exactly one for each accepted text and none for a rejected one. So I found no other freedom inside of the tree than those three, besides the unused fields and nodes of finding 1.

**Part 3, constants.** No finding. 2,940 pairs of a constant and its literal in 45 places, for 8 integer types and their limits: 191 differ, all because a constant has its
declared type and a bare literal takes the type of its place, as documented, or because `-K` is written in another way with the same value. 101 uses of names (patterns, quantifiers, fields, variants,
parameters, `spec fn` parameters, divisors, lengths, equal indices of two `&mut`): accepted or refused with a stable code as expected. 18 programs gave the expected values.

**Part 4, search.** Against 474b87d, with every certificate checked by `trothck` and none refused:

| Obligations | Steps | Lost | Won |
|---|---|---|---|
| 30,000 random | 1,000,000 | 0 | 0 |
| 8,000 random with many facts | 3,000,000 | 0 | 0 |
| 20,000 claims about elements (`same.rs` proved 967) | 1,000,000 | 0 | 0 |
| the same 20,000 | 100,000 / 20,000 / 3,000 | 1 / 4 / 9 | 1 / 4 / 21 |
| 900 natural claims among many facts | 3,000,000 | 0 | 0 |
| all 4,492 of examples, tests, benchmarks and reviews | 10,000,000 | 0 | 0 |
| 900 of the 15,219 of `frontend/`, all from the first quarter in sorted order | 10,000,000 | 0 | 0 |
| 2,400 odd claims among many facts (finding 4) | 3,000,000 | 13 | 0 |

No panic and no stack overflow, also not with 62 deep or wide obligations made by hand. With the default limit, `troth prove` accepts all 3,616 obligations of `lexer.troth` and all 11,603 of
`parser.troth`, so none of these is lost. 3,200 obligations gave the same certificates, results and steps with 1, 4 and 6 threads.

**Part 5, native pass.** 1,012 random programs with many `if`, `else if` and `match` that only do things for proofs, 3,033 runs: the results with and without the pass equal those of the Lean semantics. All
compile with rustc. Three more runs didn't end within 100,000 steps of the semantics and weren't compared. These programs weren't verified first. A mistake planted in the pass was noticed by the same script.
20 programs written by hand were verified, built and compared with `troth run`: conditions that change a variable, `return` in one branch, partial functions in branches, recursive lemmas,
95 nested `if`s, 190 `else if`s and 1,500 `if`s in a row. No difference.

## What I didn't look at

- The proofs in Lean, `trothck`, the lowering, and the native printer apart from the pass.
- The 4,492 obligations of examples, tests, benchmarks and reviews with the default limit. That run was stopped for its memory (4.2 GB).
- A second batch of 30,000 random obligations and 150 odd ones with the default limit: stopped by the time limit, so nothing is known from them.
- `step` and `serve` programs with the native pass.
- Whether the Troth lexer's own contract is weaker than its words. I only compared its results.
- Texts of more than 60 tokens in the enumeration of trees (673 texts left out, some for having over 40 trees).

## The scripts

They expect this folder as `out/` in the root of a checkout, with what they share with the last review (`cp -R research/reviews/search out; cp -R research/reviews/parser/ out`), and
`out/fits/parser.troth`, which is `frontend/parser.troth` with another `main` that takes `kind` and the arrays of a tree and returns what `all_fit` says.
All run from the root of the repository through `tools/limit.py`, and write to `out/work` (`mkdir -p out/work` first). `out/harness` builds the native programs: `front build DIR FILE` and `front fits FILE FILE`. `cases.py`, `front.py`, `typed.py`, `grammar.py`: part 1. `loose.py`, `trees.py`, `planted.py`: part 2.
`consts.py`: part 3. `hand.py`, `sameobs.py`, `shapes.py`, `noisy.py`, `natural.py`, `lost.py`, `shrink.py`, `compare.sh`, `parts.sh`: part 4; they need
`drive/` built into `target/drive`, and with the sources of 474b87d into `target/drive-old`. `ghost2.py`, `native/`, `ghosthand.py`: part 5.
`both.py`, `chains.py`, `compare.py`, `ghost.py`, `looks.py`, `many.sh`, `obs.sh`, `randobs.py`, `wide.py`, `copy.patch` and `drive/` come from `research/reviews/search`, some with small changes.
