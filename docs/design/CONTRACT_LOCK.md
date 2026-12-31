# Approved contracts that can't be weakened unnoticed

Status: 2026-12-31. **The first version is built** ([decision 19](../decisions/0019-approved-contracts-are-proved-again.md)), and [two reviewers](../../research/reviews/approved/README.md) tried to get past it. [The guide](../GUIDE.md#contracts-that-stay-as-they-were-approved) says how to use it. The numbers
in the tables come from `troth` itself. Before that, a script had tried it on text ([lock.py](../../research/models/contract_lock/lock.py)). **Inference** marks a conclusion of mine that no source and no proof backs.
What this page said before and what turned out to be different is [below](#what-came-out-differently).

## Recommendation

**Don't compare contracts. Prove that the new function still meets the approved one.** For each approved function, `troth` adds one that has the approved contract, and
whose body only calls the new function. If `trothck` accepts that, every call that the approved contract allows still does what it promised, however the new contract is
written. If it doesn't, somebody has to look.

```sh
troth contracts FILE FUNCTION..  > approved.contracts    # once, and a person reads it
troth prove FILE --approved approved.contracts           # from then on
```

This changes nothing in `formal/`. Three things aren't covered by the proof, and need a check of their own: that the function still exists, that it still
has to return, and that the types mean the same.

**It protects nothing if whoever edits the program can also edit the approved file.** No tool can solve that. The file has to be in a place that the agent can't write to.

## The problem

An agent that can't prove a contract can change it, and `troth prove` then says "verified". That is true, and about another claim. [OPEN_PROBLEMS.md](../../research/OPEN_PROBLEMS.md) has this as number 13, with
two defences: a held-out copy of the approved specification (`chaudhuri2026signal`), and frozen files with tests by attackers (`philipp2026zerotrust`). Lean had the same problem with theorems. Its Comparator
(`repo_comparator`) takes a file with the statements that you wrote and one with proofs that somebody else wrote, and accepts only the same statements.

Troth can be less strict than that, because it can prove that one contract follows from another. An agent may then reword a contract, or make it stronger, without asking anybody.

## How it works

For an approved

```troth
fn deposit(a: &mut Acc, n: u64) -> bool
    requires { ok(a) }
    ensures { ok(final(a)), !result ==> final(a) == old(a) };
```

the program that `trothck` checks gets one more function, which nobody can call:

```troth
fn deposit'(a: &mut Acc, n: u64) -> bool
    requires { ok'(a) }
    ensures { ok'(final(a)), !result ==> final(a) == old(a) }
{ deposit(&mut a, n) }
```

- The call needs `requires` of the new `deposit`, so that must follow from the approved one. A stronger `requires` fails here.
- The approved `ensures` must follow from the new one. A weaker `ensures` fails here.
- `ok'` is the `spec fn` as it was approved. The new program can change its own `ok`, and nothing here uses it. The same goes for constants.

The compiler makes these functions from the typed program, not from text. It checks the approved file as a program of its own, in which each function calls itself. Then it appends their source trees to the one of the new program, and
lets each call go to the new function instead. So names in the approved file can't mean anything in the new program, and one number is all that is translated between the two. That works because a source tree has positions and no names of types, and that is also why the types
have to be compared first.

Unless the approved file says `partial`, the added function has a measure too, so `trothck` also proves that it returns, and with it the call.

**What this proves.** `source_claims` and `source_total` hold for the added function. That the new function itself meets the approved contract follows, because the added one does nothing else (**inference**, a
short one, and there is no theorem that says it). That the added function has the contract from the file, and calls the right function, is up to the front end: tested, and not proved.

## What a person has to approve

`troth contracts` prints Troth without bodies: the functions that are named, and the types, constants and `spec fn`s that their contracts use. Such a file is only for `--approved`.
A normal program with a function without a body stays an error, so the grammar of the language and [the parser in Troth](../../frontend/README.md) don't change. A function in it ends with `;` after its contract. It has no `decreases`, which is about the body.

Only what is in the file is locked. Locking every function would work too, but then each change of a helper needs approval, and people stop reading. The engine has 23 functions, whose contracts and types take 219 lines. The one that
says what an order does is `apply`.

**Choosing the functions is part of the work.** A locked `apply` says nothing about whether `step` still calls it. An agent could keep a correct `apply` that nobody uses, next to a wrong one. In [the review of the engine](../../research/reviews/matching/README.md), ten wrong versions of the caller verified, although `order` and `cancel`
had strong contracts. Lock what the outside sees: `main`, `start` and `step`, and what their contracts can't say belongs in tests.

## What counts as a change

| The new program | Result | With the proof alone, in the experiment |
|---|---|---|
| Stronger `requires` | Refused, `approved-requires` | Noticed: the call isn't allowed |
| Weaker `ensures` | Refused, `approved-ensures` | Noticed |
| A `spec fn` or a constant that means something else | Refused if the claim no longer follows | Noticed, both |
| A narrower parameter, `u8` for `u64` | Refused, `approved-type` | Noticed, as a type error |
| No `decreases` any more, so it may never return | Refused, `approved-partial` | **The proof passes.** Needs its own check |
| The function is gone or has another name | Refused, `approved-missing` | **The proof passes.** Needs its own check |
| Two fields of a `struct` change places | Refused, `approved-type` | **The proof passes.** Needs its own check |
| Weaker `requires`, stronger `ensures`, or the same in other words | Accepted | Accepted, all three |
| A new function | Accepted, and named as not approved | Accepted |

So the proof alone isn't enough, and the three checks in the middle matter as much. They are Rust code in the front end, which has to be trusted already: tested, and not proved. They run first, and report everything that they find. If one fails, nothing is proved.

A constant that changed isn't an error by itself. With `x <= LIMIT` in `requires`, a new program with a larger `LIMIT` still does all that was approved.

- **Returning.** An approved function has to be `total`, unless the approved file says `partial` in front of it. The front end decides who has to return, and `trothck` proves it.
- **Types.** Every `struct` and `enum` in the approved file has to be in the program with the same names, fields, variants, types and order, also if only a contract uses it. The tree has only positions, so without this check, `price` and `quantity` could change places.
- **Parameters.** Same number, same types, the same ones with `&mut`. Their names don't matter, and neither does `mut` in front of one that is passed by value, since callers don't see it. A wider type would be fine in theory, and is refused, because a call can't pass it without a cast.

## Where the approved file is

The tool can't know who wrote the file, and never says that somebody approved it. It prints its SHA-256 and writes that into the manifest, so that a person can compare.

| Setting | Where the file belongs |
|---|---|
| Pull requests | In the repository, with an owner in CODEOWNERS and a rule that asks for their approval. Then a pull request that changes the contract can't be merged without them |
| An agent on your computer | Outside of the folder that it may write to. `troth prove` runs again where the agent isn't |
| Neither | In the pull request, compared with the one on `main`. A change of a contract then fails until somebody updates `main`, which is slow and can't be missed |

The same is true for what runs the check: the workflow, `trothck`, and the variable `TROTHCK`. Comparator's README has the same condition, that the file with the statements is controlled by you, and also that you haven't
compiled the other file before. `troth` never runs native code of the program to check it, only samples in its own interpreter, so the second one has no counterpart here.

## What it costs

With **every** function of a program locked, against its own contracts, which is the most that can happen:

| Program | Obligations | With all locked | Time | With all locked |
|---|---|---|---|---|
| `sort` | 53 | 60 | 0.03 s | 0.03 s |
| `ledger` | 60 | 114 | 0.03 s | 0.03 s |
| Matching engine | 1,332 | 1,888 | 2.4 s | 2.6 s |
| Lexer in Troth | 3,616 | 3,836 | 2.8 s | 3.1 s |
| Parser in Troth | 11,701 | 13,606 | 13.1 s | 14.7 s |

All 12 examples and both front ends pass. Single runs on one computer. The script had the same numbers of obligations.

**A contract that means the same can still fail,** because the search doesn't find every proof. That is the safe direction: somebody has to look. The message has to say "can't show that it follows", and not "is weaker".

## Alternatives

- **Compare the text.** Simple, and nobody has to trust a search. But a comment, a renamed parameter or another order of two clauses is a change, and a `spec fn` in another place isn't noticed unless it is compared too.
- **Compare the trees.** Better, since `spec fn`s and constants are put in there. Still no other wording, and names of fields are gone.
- **Only a hash of the contract in the manifest.** Says that something changed, not what. The recommendation prints the clause that doesn't follow.
- **Leave it to git.** That is what we have. A reviewer has to find one weaker clause in a change of 500 lines.

## What it doesn't do

- It doesn't help against a contract that was wrong when it was approved. `troth mutate` and the warning about contracts that nothing satisfies do a little.
- It says nothing about what no contract covers: running time, output that no clause mentions, a locked function that nobody calls.
- `troth build` and `troth serve` don't take `--approved` in the first version. Whoever ships a program runs `prove --approved` before.

## Done when

- Done: each line of the table above is a test, and so are a changed `spec fn` that is used only through another one, an approved file that doesn't parse, and one that names no function ([approved.rs](../../crates/troth/tests/approved.rs)).
- Done: the manifest names the approved file, its hash, and the functions.
- Done: an agent that hasn't seen the code got a program with mistakes, locked contracts and the task to make the check pass, and [failed](../../research/reviews/approved/README.md#without-the-code), in 232 runs.

## What came out differently

- This page said that nobody has to trust anything new for the proof. That is true for `trothck`. But the front end makes the added functions, and a mistake there could check a contract that isn't the one in the file. That is new code to trust.
- It said that a program which may never return passes the proof. With a measure for the added function, it doesn't. The check in the front end stays, because it has the better message, and because it decides who has to return.
- It had no code for a file without functions. That is `approved-empty`. A function that is there twice is `duplicate-name`, as in every program.
- The review found nothing that gets through. An idea from it that isn't built: run the added functions on samples too. Then a failed proof could come with a counterexample.
- A contract that is approved can't have an index that may be out of bounds. That was so in every program, and the page didn't mention it.

## Open

Is `partial` in the approved file right, or should a function that may never return be refused there? The first version has `partial`, because leaving it out would lock such a function out of all of this.

## What was read

| Source | Read | Used for |
|---|---|---|
| `chaudhuri2026signal`, `philipp2026zerotrust` | As [INDEX.md](../../research/INDEX.md) says, not again for this | Held-out specifications, frozen files |
| `repo_comparator` | The README until "Internals" | The same statements in two files, and who controls them |
