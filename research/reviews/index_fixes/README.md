# Review of the fixes to the check of indices in contracts

I am an AI reviewer (Claude). I wrote none of the code, but this doesn't replace a review by a person. "Observed" means that a command showed it,
"inferred" that I read it in the code.

Reviewed: commits 9a5cdc5 and 32f8d81, which answer the [first review](../indices/README.md), as their code is in 7e7937d: `inside`, `inside_chain`,
`unless`, `both`, `plain` and `claim` in `tree.rs`, `outside` in `interp.rs`, the notes in `report.rs`, and `first_label` in `mutate.rs`.
Arrays of structs, tuples and enums came later and are included.

**Result: I found no contract that is accepted although it can need an index outside of an array, and none that is right and refused because of the new shape
of the conditions. I found six smaller problems: two about what repeated expressions cost, and four about messages.**

## Findings, the most severe first

I didn't try any of the fixes that I suggest.

### 1. Two indices in turns still fill the memory (low, observed)

`both` drops a condition only if it is the same tree as all of what is there before it. The commit says "The same index many times is one condition", and
KNOWN_LIMITATIONS.md "The same use again counts once". That isn't so if two uses alternate:

```troth
spec fn s0(a: [u8], i: u64, j: u64) -> u64 { a[i] + a[j] }
spec fn s1(a: [u8], i: u64, j: u64) -> u64 { s0(a, i, j) + s0(a, j, i) }
// .. and so on, up to
spec fn s11(a: [u8], i: u64, j: u64) -> u64 { s10(a, i, j) + s10(a, j, i) }
fn f(a: [u8], i: u64, j: u64) requires { i < a.len(), j < a.len() } ensures { s11(a, i, j) >= 0 } { }
```

There are two indices, and thousands of conditions. `troth prove` stops at 1.5 GB after 15 s (`TROTH_MEMORY_MB=1500`). Without the check of indices, it takes 0.2 s.
One function less takes 2.6 s instead of 0.1 s. There is no answer, so nothing wrong is accepted.

In the tree, the conditions of `s0(a, i, j)` and `s0(a, j, i)` are two different calls, on every level. That they come to the same two indices only shows after `trothck` has put the arguments in.
So comparing more parts in `both` wouldn't help here. It would for `a[i] + a[j] + a[i] + a[j]`, which has four conditions now instead of two.
The sure fix is the sentence in KNOWN_LIMITATIONS.md. A fix in `tree.rs` has to compare conditions with the arguments in them.

### 2. Expressions without an index still count twice in two places (low, observed)

The commit says "Without an index, nothing counts twice against the limits any more". `inside` still translates the value of a `match`, and the arguments of the
first call of each spec function, before it knows that there is no index in the arms or the body. `spec` counts them again:

```troth
spec fn g0(i: u64) -> u64 { i }
spec fn g1(i: u64) -> u64 { g0(i) + g0(i) }
// .. and so on, up to
spec fn g17(i: u64) -> u64 { g16(i) + g16(i) }
spec fn t(i: u64) -> bool { true }
fn f(i: u64) ensures { t(g17(i)) } { }
```

This is `spec-too-large`, and so is `match E::A(g17(i)) { E::A(k) => true, E::B => true }`. Both verify without the check, and `ensures { g17(i) >= 0 }`
verifies with it. It needs a contract near the limit of 1,000,000.

Fix, in `spec_call` and `spec_match` of `tree.rs`, or in LANGUAGE_SPEC.md, which could say that these count twice.

### 3. The note about an index is on claims that have none (low, observed)

`indexed` is one flag for all contracts of a function. So one index anywhere brings the note to every claim that looks like one:

```troth
fn f(a: [u8], x: i64) -> i64 requires { a.len() > 0, a[0] == 0 } ensures { result >= 0 } { x }
```

For `0 <= x` it says "this can come from an index in the contract, which must not be out of bounds". `ensures` has no index, and it is just false for `x = -1`. This is what
finding 3 of the first review was about. The same happens with `ensures { x >= 0, a.len() > 0 ==> a[0] >= 0 }`.

### 4. The note is missing if an arm has no index (low, observed)

`is_index` wants both sides of a `&&` to be about an index. Below `||` or a quantifier, an `if` or `match` with an arm without an index has `true` on one side:

```troth
fn f(a: [u8], i: u64, c: bool) ensures { i > 5 || (if c { a[i] >= 0 } else { true }) } { }
fn g(a: [u8], n: u64, c: bool) ensures { forall k in 0..n: if c { a[k] >= 0 } else { true } } { }
```

Both are refused, as they should be, but without the note. With `a[k] < 256` instead of `true` it is there.

For 4, `is_index` in `report.rs` could accept `true` next to an index. For 3, one flag for `requires` and one for `ensures` would help in the first example, but not if both clauses
are in one `ensures`: a failed claim has the position of the result, and doesn't say which clause it is from. Saying "if this comes from an index in the contract, .." would be true for all.

### 5. `troth mutate` can point into another function (low, observed)

`first_label` skips every `prove` at the start, also one that the user wrote. If the body has nothing else, it finds no label and takes the first one of the file:

```troth
fn first(x: u64) -> u64 ensures { result == x } { x }
fn only(m: &mut [u8]) ensures { final(m).len() >= 0 } { prove m.len() >= 0; }
```

says `survives: a.troth:1:51: return at once` for `only`, and 1:51 is the `x` in `first`. Before 9a5cdc5, it was the position of the `prove` (inferred from the code before). An empty body is fine.

Fix, in `first_label` of `mutate.rs`: use the label of the `prove` if there is nothing after it.

### 6. `troth run` blames the body if `requires` takes too long (low, observed)

`troth run` says now if it couldn't check `ensures`. For `requires` it doesn't, and what `requires` uses up is missing for the body:

```troth
fn q(n: u64) -> u64 requires { forall k in 0..n: k < 5 } { 1 }
```

`troth run FILE q 9000000000` says "`q` didn't finish within the limits of the interpreter", with exit code 1. The body has one step, and `requires` is false from `k = 5` on. With 90 instead,
it says "these arguments don't satisfy `requires`" and `1`. Fix, in `run` of `interp.rs` and in `main.rs`: a budget of its own for `requires`, and the same note as for `ensures`.

## Why merging is safe

Inferred. `both(p, q)` drops `q` if it is the same tree as `p`. That loses nothing if both are read in the same place, since a variable of a quantifier or an argument is a number there that depends on what is
around it. I checked each call:

- in `claim`, both come from the same clause, with nothing around them;
- in `inside`, `always` is translated before a quantifier, an arm or a spec function is entered. What comes after it is put together after leaving, as `All`, `Case` or `App`;
- the two halves of one index have the same index and array;
- in `inside_chain`, all parts of a chain are in the same place, and what the later parts need is below `==>` or `||` before it is compared.

So a use under a condition and one without never look the same. `plain` says that the condition of a body is `true`. It doesn't depend on the arguments, because a body sees only `Arg`,
and the conditions of the arguments are added before `plain` is asked.

## What did not break

| What | Amount | Result |
|---|---|---|
| `oracle.py run`: the condition of random clauses in `ensures`, `requires`, `prove` and `invariant`, by my evaluator, `trothck run` and the interpreter | 1,840 programs, 1,169,266 runs. In 226,825, the clause is true with an index outside | no difference, and the tree is the one without the check apart from the condition |
| `oracle.py prove`: `troth prove` on such clauses, against 150 inputs for each function | 3,360 functions, 759 proved. 640 others verify without the check, and one of the inputs breaks them | none verified that one of the inputs breaks |
| `hand.py`: small programs by hand | 562 functions, 421 of them with an index that can be outside | exactly those are refused |
| `../arrays_of_structs/claims.py 910000 910500`: random functions with loops and calls | 371 false contracts and 127 true ones | none of the false ones verified, 115 of the true ones did |
| `../indices/guarded.py`: right contracts | 26 | all verify |
| `chains.py`: right contracts, long or large | 106 | see below |

`oracle.py` is the one of the first review with more in it: elements that are structs, tuples and enums, with their fields, `match` on them and `permutation`; chains of 2 to 5
parts of `&&`, `||` and `==>` in each other; and one or two indices that come again and again below `if`, `match`, `!`, `==`, quantifiers and in calls of spec functions, of which some ignore
their arguments. It compares the condition itself with an evaluator that is independent of `tree.rs`, so it doesn't depend on what the search can prove.

In the `prove` runs, one function verifies without the check, is refused with it, and none of my inputs breaks it (`f0r` of seed 45). It is refused rightly: with `p2 = 3`, four elements in `p0` and two in
`p1`, its `requires` is true and needs `p1[3]`. The interpreter says so too. My inputs have at most three elements.

`planted.py` puts 23 mistakes into `tree.rs`, among them those that these two commits could have made: a call of a function without an index forgets its arguments, a function counts as `plain`
too early, the parts of a chain get lost or mixed up, and a use under a condition replaces one without. All are noticed within 60 programs. An earlier version of `oracle.py`
missed one, a chain that mixes `&&` and `||`, so I made these more frequent. 640 of the 1,840 programs are from that version.

`chains.py` compares three versions: without the check, with the condition for `&&` and `||` in its shape before 9a5cdc5 but the rest as now, and now. Every chain that verifies without the check also verifies with it, up to 60
parts, or 60 calls with 10 parts each. What doesn't is in findings 1 and 2.
7 of the 106 are too large in all versions, so they show nothing. The new shape is as fast as the old one or faster, and almost 6 times faster for 60 calls (1.7 s instead of 9.8 s).

```sh
export TROTH=target/release/troth TROTHCK=formal/.lake/build/bin/trothck OLD=COPY1/target/release/troth FLAT=COPY2/target/release/troth
export INTERP=COPY3/target/release/examples/interp TROTH_MEMORY_MB=1500
python3 tools/limit.py --seconds 118 4 python3 research/reviews/index_fixes/hand.py
python3 tools/limit.py --seconds 118 4 python3 research/reviews/index_fixes/oracle.py run 1000 1700
INPUTS=60 python3 tools/limit.py --seconds 118 4 python3 research/reviews/index_fixes/oracle.py run 2000 2500
TROTH_MEMORY_MB=900 INPUTS=150 python3 tools/limit.py --seconds 170 4 python3 research/reviews/index_fixes/oracle.py prove 0 60    # also 100 190, 200 290
python3 tools/limit.py --seconds 150 4 python3 research/reviews/index_fixes/planted.py COPY3 0 8
python3 tools/limit.py --seconds 200 4 python3 research/reviews/index_fixes/chains.py or
```

The copies are copies of the repository, built with `cargo build --release --bins --examples`. In COPY1, `inside` in `tree.rs` begins with `return Ok(TRUE)`. In COPY2, it doesn't use `inside_chain`, but treats `&&` and `||`
like `==>`. COPY3 has `interp.rs` of the first review in `crates/troth/examples/`. `planted.py` leaves it built with the last mistake, so build it again before using its `troth`.

## Outside of these commits

A chain of 67 parts such as `a[0] > 0 || a[1] > 0 || ..` is `nesting-too-deep` (observed). LANGUAGE_SPEC.md says that a syntax tree can have 200 levels, and this one has about 70. The parser adds a level for each operator and index to the
highest tree so far, not to its own operands, so each part counts three times.

## Not checked

- `decreases`, which is left out on purpose.
- Whether `Size` is at least the size of what `trothck` makes of a condition.
- Loops: `oracle.py` tests invariants only on a loop that doesn't run. Loops that run are in 7 programs by hand and in `claims.py`, where only 3 of the false contracts were invariants.
- Arrays with more than 3 elements in `oracle.py`.
- Values outside of `i128`, and quantifiers over more than 40 values.
- That what is refused is always reported in the right place: I read the messages of about 30 functions.
- The numbers in BENCHMARKS.md. The tests of the repository, clippy and Linux.
