# Claims about what functions return

Status: 2027-01-01. A proposal that only its author has read. **Nothing of it is built**, and building it needs the owner's yes. What the front end would make of a claim was written by hand and tried, in [research/models/calls](../../research/models/calls/). **Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

1. **Add `claim`**: parameters, `requires`, some calls, and `ensures` about what they returned. The front end makes a function of it that makes the calls. Nothing changes in `formal/`.
2. **Add `run(text)`** for such a claim: everything that a program with `start` and `step` does with an input, in whatever pieces it comes.
3. **Keep calls out of formulas.** `ensures { f(x) == 3 }` with a real call in it would change the meaning of core, the checker and about 750 lines of proofs. It buys one thing that claims don't: using a claim in the proof of something else.
4. **Two other wishes need designs of their own**, [closed definitions](#closed-definitions) and [code that calls a `spec fn`](#code-that-calls-a-spec-fn). I had guessed that one design could cover all three. It can't, unless core gets function symbols.

It makes the right claim short to write and to read. It doesn't make anybody write it.

## The problem

A contract speaks of its own arguments and result. What a program does as a whole, such as "whatever comes in, `start` and `step` answer it rightly", has to be a function that calls them, and then the claim is in its body as much as in its contract. For the [JSON parser](JSON.md) that is 61 lines, with a loop, and all of them have to be read.
Two reviews in a row [found wrong programs that were verified](../../research/reviews/json/README.md), because the claims were about something else than they seemed.

## What it looks like

```troth
/// If there is a way to read `text` as JSON, it is written, and not refused.
claim every_json(text: [u8], theirs: Json)
    requires { text.len() <= LONGEST, is_json(text, theirs) }
    let (before, end, last, out) = run(text);
    ensures { is_json(text, end.parsed.json), is_compact(text, end.parsed.json, end.at, out) }
proof {
    same_text(text, end.bytes, theirs);
    accepts(end.bytes, theirs, end.parsed);
    same_answer(text, end, last, out);
}
```

**It says:** for all values of the parameters that satisfy `requires`, these calls are allowed, they return, and `ensures` is true of what they returned. Nobody has to read `proof`. Both claims about the JSON parser are 11 lines then, without comments, instead of 61. The specification, 105 lines, has to be read as before.

**`run(text)`** gives four values: the state `before` the end of the input, the state at the `end`, the `last` thing that was written, and `out`, all that was written. To prove anything about it, the program says what holds while it reads, in a `spec fn` with a fixed name. That is for the proof too, and a wrong one proves nothing:

```troth
spec fn reading(text: [u8], s: State, out: [u8]) -> bool { .. }    // after reading `text` and writing `out`
```

## What the front end makes of it

```troth
fn every_json'(text: [u8], theirs: Json, cuts: [u64]) -> (State, State, [u8], [u8])
    requires { cuts'(text, cuts), text.len() <= LONGEST, is_json(text, theirs) }
    ensures { is_json(text, result.1.parsed.json), is_compact(text, result.1.parsed.json, result.1.at, result.3) }
{
    let (before, written) = read'(text, cuts);
    let (end, last) = step(before, [0; 0]);
    let out = join'(written, last);
    // `proof` stands here
    (before, end, last, out)
}
```

`cuts` says where the pieces end, so the claim holds for every way to cut the text. `read'` is the loop from `start` on, with `reading` as its invariant, and is [always the same](../../research/models/calls/read.troth), as are [three helpers](../../research/models/calls/generated.troth). No program can call these functions, and `troth build` leaves them out.
`troth --approved` and the loop of `troth serve` already [work like this](CONTRACT_LOCK.md#how-it-works).

**What that proves.** `source_claims` and `source_total` hold for the added function, and it returns what the calls returned. So the claim is true of these calls (**inference**, a short one, as for approved contracts). That `troth serve` and the native program do what `run` says is trusted and tested, as now.

## What it catches

Each wrong program keeps the claims and is wrong elsewhere. "Not proved" could also mean that the search gave up, so each was run too, on a text for which a claim is false. [check.py](../../research/models/calls/check.py) and [json.py](../../research/models/calls/json.py) do both.

| Program | Before | With claims | Shown false by |
|---|---|---|---|
| [`always_refuses`](../../research/reviews/json/claims/always_refuses.troth): answers `not JSON` to everything | verified | not proved | `1` |
| [`wrong_start`](../../research/reviews/json/claims/wrong_start.troth): starts with a `[` that nobody sent | verified | not proved, and `troth prove` prints a counterexample | `1]` |
| [`forgets`](../../research/reviews/json/claims/forgets.troth): leaves out the piece that is too much | verified | not proved | `[1,1,1]` with a limit of 4 |
| A space for each piece before the right answer (new) | verified | not proved, with a counterexample | `1` |
| [`two_steps`](../../research/reviews/json/two_steps.py): the real parser, refuses everything | verified, until the claims began at `start` | not proved | `1` |
| `one_length`: refuses texts of 4,321 bytes | the same | not proved | 4,321 digits |
| The right small parser, the right JSON parser, and [`upper`](../../examples/loops/upper.troth), which writes while it reads | | **verified** | |

[`never_returns`](../../research/reviews/json/claims/never_returns.troth), a proof that loops forever, isn't in the table. A claim gets a measure, so `trothck` itself refuses a proof without one. Approved contracts work that way, and it wasn't tried again here.

**What gets through:** whatever no claim says. `every_json` alone doesn't notice `forgets`, because it only speaks of short texts. Only `only_json` does, and only because it has no limit in `requires`. So `troth prove` should print a note if there is a `step` and no claim has a `run`.

## Rules

- **Calls stand in `let`s, in front of `ensures`, and not inside of formulas.** Each is made, whatever the clauses say, so its `requires` has to follow. A claim with `if a { f(x) }` is a claim with `requires { a }`.
- **A call for every `i`** is a claim with a parameter `i`. "There is a" can't be said, as everywhere in Troth. A result has to be the witness, as `end.parsed.json` is here.
- **`&mut`**: `let mut b = a; let r = push(&mut b, x);`. In `ensures`, a name has the value that it has after the last call.
- **`proof` can't change what was returned**, can't leave the claim with `return`, and has to end. The first two are checks of the front end, and the third is one of `trothck`.
- **No claim about a `partial` function**, as with `--approved`.
- **No `run` in a program that has a `main`.** `troth build` would start that and not the loop, and the claim would be about what never runs. [A review](../../research/reviews/json/README.md#3-the-finished-program) found such a program.
- **With `--approved`**, a claim in the approved file needs one of the same name in the program, with the same parameters and the same calls. The front end compares these, and for the rest `trothck` checks a function with the approved clauses that only calls the new claim. Without the comparison, a claim could be pointed at a right function that nobody uses, as `two_steps` did.
  `troth contracts` prints claims without `proof`.

**Another way for `proof` was tried:** an ordinary function that gets the results, so that no new rule is needed. It has to repeat what `step` ensures, under conditions. `only_json` wasn't proved like that, and the JSON parser had 1,116,637 parts of formulas, where 1,000,000 are allowed.

## What it can't do

- **Two calls are two calls.** `let a = f(x); let b = f(x);` doesn't give `a == b`, unless the contract of `f` does. It is true, and a claim can't show it.
- **A claim is no lemma.** Another function that calls `f(x)` can't use what a claim says about `f(x)`.
- **It doesn't make a weak contract strong.** Each call is known by its contract, so what a claim needs has to be in there.

## Calls in formulas

For those three, a formula has to be able to say `f(x)`, and `f` means something only in a program:

- `Term.eval` and `Form.eval` get the values of variables and no program, and an obligation is valid if it holds for all values. All of `VCGen`, `SymExec`, `Check` and the lowering is proved on top of that: 756 lines in 14 files mention an evaluation.
- Every formula can be evaluated today, and audited runs do that. A call may not return. So only functions with a measure could be named, or a call that doesn't return needs a value.
- `&mut` parameters, faults and `requires` of the called function need an answer inside of a formula.
- The contract of `f` may speak of `f`. To use it in the proof of `f` needs the same order as calls do.

A way that seems possible (**inference**): the evaluation gets a table of what each function returns, a call adds the fact `result == f(x)`, and the checker learns that equal arguments give equal results. Then the proof fills the table with what the program does. That is a change of all definitions that somebody has to read, and the owner read them as they are. **Not now.** If a second program needs a claim as a lemma, this is the next step, and claims stay as they are.

## Closed definitions

A `spec fn` that isn't expanded until a proof says so. Claims don't help: what the front end adds is expanded like everything else. What would help is a symbol in core for a formula with a name. That symbol needs no program, only the definition, so it costs less than calls in formulas, and calls could use it later.

Two things that came up here speak for it:

- **The JSON parser is at the limit.** All its formulas together, expanded, have 929,772 parts, and 1,000,000 are allowed for a program. With these claims it is 976,252. One more function with a contract about a whole `Json` may not fit. Raising the limit helps for a while, and the search still gets all the facts.
- `same_text` and `same_output` exist only because the search can't put an equal array into an expanded definition.

It should have its own design, and I would do it next. Until then, the limit should count each function, or be higher. It is there so that `trothck` doesn't fill the memory, so that has to be measured first.

## Code that calls a `spec fn`

Here code uses a specification, which is the other way round. It can be had without any change in `formal/`, in one of two ways. [twins.py](../../research/models/calls/twins.py) tried the first on three programs: a function with the same body, whose `ensures` says that both are the same.

| Program | `spec fn`s | Without a quantifier | Verify as functions of their own |
|---|---|---|---|
| JSON parser | 87 | 35 | 15 |
| Lexer | 52 | 19 | 8 |
| Matching engine | 34 | 18 | 6 |

The others index an array or add two numbers, which is fine where they are used and not for all arguments. Or they call another one behind a `&&`, where code can't call anything. So the second way is better: **the front end expands the body where code calls it**, as it does in contracts, with each argument evaluated once. Then the checks for bounds and overflow are made there, where enough is known (**inference**, not tried). It is a small change, and independent of claims.

## Cost

Estimates, by the size of what does similar things: `approved.rs` has 200 lines and `step.rs` 66.

| | |
|---|---|
| Rust: parsing, types, the added functions, messages, `--approved`, `troth contracts` | 500 to 700 lines |
| `frontend/parser.troth`, which has to read the same language | 100 to 200 |
| `formal/`, `crates/prover`, `interp.rs` | nothing |
| Documents | GUIDE, SOURCE.md (that a claim is a function), a decision record |
| Trusted in addition | That the front end makes the function that this page says. `troth tree` shows it |

First `claim` with plain calls, then `run`, then `--approved`. After the second step, the last 61 lines of `exact.troth` can go.

## Open

- **A program that writes more than it reads** can't show for every text that `out` fits into an array. `run` may need a `requires` of its own.
- **Signatures in an approved file.** A claim names `step`, and the approved file is compiled alone. It needs a line that says what type `step` has, and doesn't approve its contract.
- **Names.** `claim`, `proof`, `run` and `reading` would mean something. `claim` and `proof` are new words, and `run` is one only inside of a claim.

## What was read

- [RPP](https://arxiv.org/abs/1606.00678) for Frama-C does this for C since 2016: a property that names several calls becomes a wrapper function, and a logical function with an axiom makes the property usable in other proofs. So both halves are known, and nothing here is new. I read the abstract and the section about the transformation, and the abstract of [the later paper](https://arxiv.org/abs/1801.06876).
- [Verus](https://verus-lang.github.io/verus/guide/exec_to_spec.html) can make a specification function from executable code, and lets proofs use it under the same name. It can be open, closed or opaque.
- [Dafny](https://dafny.org/dafny/DafnyRef/DafnyRef) has `opaque` and `reveal` for closed definitions, and gives them to avoid slow proofs.
