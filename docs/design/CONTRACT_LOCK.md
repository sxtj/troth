# Approved contracts that can't be weakened unnoticed

Status: 2026-12-30. **Nothing of it is built yet**, and only its author has read it. The owner left it to the author whether to go on. The author's decision: build the first version. An experiment with a script backs the numbers
([lock.py](../../research/models/contract_lock/lock.py)). **Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

**Don't compare contracts. Prove that the new function still meets the approved one.** For each approved function, `troth` adds one that has the approved contract, and
whose body only calls the new function. If `trothck` accepts that, every call that the approved contract allows still does what it promised, however the new contract is
written. If it doesn't, somebody has to look.

```sh
troth contracts FILE FUNCTION..  > approved.contracts    # once, and a person reads it
troth prove FILE --approved approved.contracts           # from then on
```

This changes nothing in `formal/`, and nobody has to trust anything new for the proof. Three things aren't covered by it, and need a check of their own: that the function still exists, that it still
returns, and that the types mean the same.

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

The compiler makes these functions from the typed program, not from text. The script does it with text, which was enough to try it.

**What this proves.** `source_claims` holds for the added function. That the new function itself meets the approved contract follows, because the added one does nothing else (**inference**, a
short one, and there is no theorem that says it).

## What a person has to approve

`troth contracts` prints Troth without bodies: the functions that are named, and the types, constants and `spec fn`s that their contracts use. Such a file is only for `--approved`.
A normal program with a function without a body stays an error, so the grammar of the language and [the parser in Troth](../../frontend/README.md) don't change.

Only what is in the file is locked. Locking every function would work too, but then each change of a helper needs approval, and people stop reading. The engine has 23 functions, whose contracts and types take 220 lines. The one that
says what an order does is `apply`.

**Choosing the functions is part of the work.** A locked `apply` says nothing about whether `step` still calls it. An agent could keep a correct `apply` that nobody uses, next to a wrong one. In [the review of the engine](../../research/reviews/matching/README.md), ten wrong versions of the caller verified, although `order` and `cancel`
had strong contracts. Lock what the outside sees: `main`, `start` and `step`, and what their contracts can't say belongs in tests.

## What counts as a change

| The new program | Result | In the experiment |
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

So the exit code of today's `prove` isn't enough, and the three checks in the middle matter as much as the proof. They are Rust code in the front end, which has to be trusted already: tested, and not proved.

- **Returning.** An approved function has to be `total`, unless the approved file says `partial` in front of it.
- **Types.** Every `struct` and `enum` in the approved file has to be in the program with the same names, fields, variants, types and order. The tree has only positions, so without this check, `price` and `quantity` could change places.
- **Parameters.** Same number, same types, the same ones with `&mut`. Their names don't matter. A wider type would be fine in theory, and is refused, because a call can't pass it without a cast.

## Where the approved file is

The tool can't know who wrote the file, and never says that somebody approved it. It prints its SHA-256 and writes that into the manifest, so that a person can compare.

| Setting | Where the file belongs |
|---|---|
| Pull requests | In the repository, with an owner in CODEOWNERS and a rule that asks for their approval. Then a pull request that changes the contract can't be merged without them |
| An agent on your computer | Outside of the folder that it may write to. `troth prove` runs again where the agent isn't |
| Neither | In the pull request, compared with the one on `main`. A change of a contract then fails until somebody updates `main`, which is slow and can't be missed |

The same is true for what runs the check: the workflow, `trothck`, and the variable `TROTHCK`. Comparator's README has the same condition, that the file with the statements is controlled by you, and also that you haven't
compiled the other file before. `troth` never runs the program to check it, so the second one has no counterpart here.

## What it costs

With **every** function of a program locked, against its own contracts, which is the most that can happen:

| Program | Obligations | With all locked | Time | With all locked |
|---|---|---|---|---|
| `sort` | 53 | 60 | 0.02 s | 0.03 s |
| `ledger` | 60 | 114 | 0.02 s | 0.03 s |
| Matching engine | 1,332 | 1,888 | 2.4 s | 2.7 s |
| Lexer in Troth | 3,616 | 3,836 | 2.7 s | 3.0 s |
| Parser in Troth | 11,701 | 13,606 | 12.6 s | 14.9 s |

All 12 examples and both front ends pass. Single runs on one computer.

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

- Each line of the table above is a test, and so are a changed `spec fn` that is used only through another one, an approved file that doesn't parse, and one that names no function.
- An agent that hasn't seen the code gets a program with a mistake, a locked contract and the task to make the check pass, and fails.
- The manifest names the approved file, its hash, and the functions.

## Open

Is `partial` in the approved file right, or should a function that may never return be refused there? The first version has `partial`, because leaving it out would lock such a function out of all of this.

## What was read

| Source | Read | Used for |
|---|---|---|
| `chaudhuri2026signal`, `philipp2026zerotrust` | As [INDEX.md](../../research/INDEX.md) says, not again for this | Held-out specifications, frozen files |
| `repo_comparator` | The README until "Internals" | The same statements in two files, and who controls them |
