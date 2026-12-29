# Audit of the foundations

Where can a guarantee get lost between the program that a user submits and the word "verified"? This audit is of commit
`558b6c4`, 2026-12-28. The reviewer is an AI agent (Claude). That isn't equivalent to a review by a person.

**Result.** No program was found that breaks its `requires`/`ensures` guarantee and is accepted. The theorems say what
SOUNDNESS.md says they say. What is lost lies between them and the word "verified": the truth of `prove` and invariants
has no theorem at this commit (F1), and "verified" is also printed when a contract is true only because a run never ends
(F2) or when code was left out (F3). The branch `claims` (`285153f`) adds a theorem for F1. Section 5 reviews it: it
holds up, with two small gaps.

## 1. What is guaranteed

Notation: `S` is a source tree, `f` its function number `i`, `a` a list of values. `run n` is `Src.runFn S n i a`
(`formal/Troth/Source.lean:404`), which gives `done v`, `fault e`, or `timeout` when the fuel `n` is used up.

| Theorem | Statement |
|---|---|
| `source_sound` (`LowerSound.lean:1007`) | If `S.check cs`, `a` has the parameters' types and satisfies `requires`, then for **every** `n`, `run n` isn't a fault, and if it is `done v`, `v` has the return type and satisfies `ensures` |
| `source_total` (`:1049`) | If also `f` has a measure, there are `n` and `v` with `run n = done v`, and `v` is as above |
| `source_run` (`:986`) | If `S` lowers to `P` and `P.ok`, then for arguments of the right types `run (n+1)` and the core run agree: same result, same fault, or for `timeout` core is still running after some `m ≥ n` steps. Needs no certificate |
| `runFn_mono` (`Fuel.lean:72`) | For `n ≤ m`: `run n = timeout` or `run m = run n`. So "the result" is well defined |
| `verified_sound`, `verified_total` (`Check.lean:953`, `:965`) | The same as the first two, for core programs and core steps |
| `type_safety` (`Typing.lean:698`) | A well-typed core program never reaches the fault `stuck`, and results have the declared types |
| `Cert.check_sound` (`Check.lean:798`) | If a certificate is accepted for the formulas `Γ`, no assignment of values makes all of `Γ` true. This covers assignments with wrong types too, so it is stronger than needed |

`S.check cs` (`LowerSound.lean:953`) means: the lowering succeeds, the core program type checks, and there is exactly
one accepted certificate for each obligation. `trothck check` exits with 0 exactly if it is true (`Main.lean:471`).

**The hypotheses.**

- *Arguments have the right types.* For arrays that includes a length of at most 2^63-1. Every accepted parameter type
  has a value, because `trothck` also requires that it contains 0 or `[]`: `(int 5 -5)` and `(int 5 10)` are refused.
- *`requires` holds.* It may be unsatisfiable. Then the theorem is true and says nothing (F4).
- *`f` has a measure.* Only this gives termination. `troth` reports it as `total`.
- *`S.check` for degenerate programs.* `(program)` with `(certs)` is accepted, and so are two functions of one name.
  Neither says anything false, since functions are numbers in the tree. A call of a missing function, empty types and
  additional certificates are refused.
- *Memory, stack and time* are unlimited in the semantics.

**Recursion.** Two functions can justify each other's contracts. That is sound for partial correctness, because a false
`ensures` can only be assumed after a call that returned. With `decreases`, every call must lower the pair of rank and
measure, and the same attacks are refused. A function with a measure can't call one without.

## 2. Findings

Severity is about how far a user may be misled. None is a soundness bug in `trothck`.

### F1 (medium). "Verified" covers `prove` and invariants, but no theorem does, and not all documents say so

`Exp.run` ignores `prove` and `invariant` (`Source.lean:392`), so for any two claims `p`, `q` the runs of `prove p` and
`prove q` are equal by definition. No theorem about `Src.runFn` can tell them apart. The gap is there in core as well:
`verified_sound` doesn't mention them, only the internal `wp` does (`Hoare.lean:65`). SOUNDNESS.md and
KNOWN_LIMITATIONS.md say this. These don't:

- `README.md`, "What is proved", and `LANGUAGE_SPEC.md:155`, "What verification establishes", don't mention it.
- The evidence manifest leaves it out of `not_covered` (`crates/troth/src/report.rs:247`).
- `THREAT_MODEL.md:21` named differential tests as the defence. There were none: `differential.rs` compares results and
  contracts, and nothing read the interpreter's `violations` (`interp.rs:59`).

*Experiment.* A front end that turns every `prove P` into `prove true` (one line in `tree.rs:447`) passes
`differential.rs` and `corpus.rs`. Six hand-written tests in `proofs.rs` notice it.

*Done here.* `crates/troth/tests/claims.rs` runs random programs and checks that no `prove`, invariant or contract in a
proved function is false. It fails for that front end. Section 4 has the statement that would close the gap, and section
5 reviews the theorem on the branch `claims`, which closes most of it.

### F2 (medium). A callee that never returns makes everything after it provable, without a warning

```
fn spin() ensures { false } { while true { } }
fn main() -> i64 ensures { result == 42 } { spin(); prove 1 == 2; 7 }
```

`troth prove`: both functions `proved partial`, `300/300 samples satisfy requires`, `verified`, exit code 0. This is
correct for partial correctness, and `partial` is printed. But the text doesn't say that none of the 300 runs ended. The
number exists (`unfinished`) and is only in the JSON output (`report.rs:53`, `:156`). `while true {}` in `main` itself
does the same. *Suggestion:* print the unfinished runs, and warn if no sample returned.

### F3 (low). Code after a statement that always returns is dropped without a word

```
fn f(x: i64) -> i64 { return x; prove 1 == 2; assert false; 1 / 0 }
```

`verified`, `total`, `0/0 obligations`. The front end doesn't put the rest into the tree (`tree.rs:391`), so `trothck`
never sees it. The core walk does the same for hand-written trees. The verdict is right, because the code can't run, but
a reader sees a `prove 1 == 2` in a verified file. *Suggestion:* a warning for unreachable code.

### F4 (low). The warning about contracts that say nothing is a search, and misses cases

`requires { x * x == 2 }` with `ensures { result * result == 2 }`: `verified`, `total`, no warning, only `0/300
samples`. `x * x + y * y + 1 <= 2 * x * y` is missed too. `vacuous` (`verify.rs:73`) asks the untrusted search for a
contradiction. Too strong are `THREAT_MODEL.md:35` ("a `requires` that nothing satisfies is reported as vacuous"),
`docs/GUIDE.md:166`, and the comment `sample.rs:2` ("some input must satisfy `requires`"; nothing enforces that).
*Suggestion:* also warn at 0 admitted samples, with other words: "no sample satisfies `requires`".

### F5 (low). Obligations after a failed claim count as accepted

```
fn f(x: i64) -> i64 ensures { result == 42 } { prove false; 7 }
```

This is `NOT verified`, but the postcondition is listed as accepted (JSON: `proved: true`), because each obligation may
use the earlier ones (`SymExec.lean:13`). The verdict is right. The number "accepted 1 of 2" and the field for a single
obligation mislead. CORE.md says how it works, the JSON output doesn't.

### F6 (information)

- The manifest's `axioms` is a constant in the Rust code (`report.rs:240`), not a result of an audit of the checker in
  use. `checker_sha256` is read after the checker ran, so a concurrent `lake build` could make it name another binary.
- LANGUAGE_SPEC says that a measure is at least 0 when an iteration starts. The checker demands exactly that
  (`SymExec.lean:147`), but `wp` promises it only for iterations that complete (`Hoare.lean:42`). It must be
  strengthened before a theorem can say it.
- `CORE.md:63` says that a parameter type may be empty. `trothck` refuses such source trees, which SOURCE.md doesn't
  say.
- `trothck check` prints nothing for an empty program and exits with 0. Someone who rechecks evidence should look at the
  tree too. GUIDE.md says so.
- SOUNDNESS.md's list of what is trusted leaves out `crates/core/src/sexpr.rs`, which reads the verdicts. An error there
  can't turn exit code 1 into "verified".
- `formal/Statements.lean` pins the text of the theorems, not the definitions behind them, such as `Src.runFn`. The
  audit script can't see a changed definition. SOUNDNESS.md says that a reader must.

## 3. Trusted base

Lines are all lines, with those that are neither blank nor a line comment in parentheses.

| Component | Lines | What is assumed | Evidence |
|---|---|---|---|
| `lexer.rs`, `parser.rs`, `ast.rs` | 870 (777) | The text is read as the user reads it | Tests with expected results and errors |
| `types.rs` | 1213 (1090) | Names, types and `total`/`partial` are right | Same, and `trothck` type checks the tree again |
| `tree.rs` | 890 (765) | The tree means what the program means | Random programs against `interp.rs`; `claims.rs` for `prove` and invariants |
| `core/source.rs` | 298 (262) | Prints the tree that was built | Same |
| `Main.lean` | 497 (437) | Reads the tree as printed; exit code | 839 trees (11 MB) printed again from what was read, no difference; hostile inputs below |
| `Source.lean` | 429 (372) | Defines what programs should mean | Read in full; compared with a second interpreter and with Rust's integers |
| `verify.rs`, `report.rs`, `checker.rs`, `main.rs`, `core/sexpr.rs` | 1400 (1232) | "Verified" only after exit code 0 | Read; tests with broken checkers |
| Lean's kernel; `propext`, `Classical.choice`, `Quot.sound` | not counted | Consistent and correctly built | `leanchecker` in `audit.sh` (not run here) |
| Lean's compiler, runtime, GMP | not counted | `trothck` computes what the definitions say | None specific to Troth |
| Operating system, hardware, Rust compiler | not counted | Work | None |

The contracts themselves, and `Fn.pre`/`Fn.post` in `Source.lean`, belong to it too. Not trusted: `crates/prover` (2,706
lines), and the lowering, obligations and certificate check in Lean, which are proved.

**Compiled code against the logic.** `partial` occurs only in `Main.lean` (the readers, and `drive`, which runs
programs). `S.check` and what it calls have no `partial`, `unsafe`, `panic!`, `get!` or `opaque`. `getD` occurs in
definitions of the semantics with an explicit default, which is what the specification says (`a[i]` out of bounds is 0).
Lean's own library replaces list functions by faster ones, with proofs (`csimp`), and integers by GMP, without.

**Exit codes.** Exceptions in `trothck` give 2. A signal, a missing program and any code other than 0 or 1 are errors in
`troth`, which exits with 2 and never says "verified" (`checker.rs`). Lean exits with 1 when memory runs out, which is
at most a rejection. Standard output isn't needed for a positive exit code, but `troth` demands that it agrees.

**From file to verdict.** `troth` compiles, prints and hashes the bytes of one read of the file.

## 4. What a theorem about `prove` and invariants should say

`foundations/Claims.lean` has complete definitions that type check at `558b6c4`. They were written before the branch
`claims` was seen. They describe a run that looks at every claim that it reaches, and gives `none` as soon as one is
false:

- `prove P`: `P` holds, with the variables as they are now and `old` as the arguments of the current call.
- `invariant I`: `I` holds each time before the loop condition is evaluated, also before the last time. An early
  `return` from the body owes nothing.
- `decreases m` on a loop: `0 ≤ m` when an iteration starts, that is after the condition was true, and `m` is smaller
  when the iteration ends normally.
- A call: the callee's `requires` holds for the arguments. If the caller has a measure, so has the callee, and either
  its rank is lower, or the ranks are equal, the caller's measure is at least 0 and the callee's is smaller. Both are
  evaluated on the arguments on entry.
- A return: `ensures` holds, for calls inside as well.

With `Audit.runFn` for this run, the statement is

```lean
∀ {S : Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Fn}, S[i]? = some f →
  ∀ {args : List Val}, Src.argsFit args f.params = true → f.pre args →
    ∀ n, Audit.runFn S n i args = some (Src.runFn S n i args)
```

- **Which runs:** all that start with arguments of the right types that satisfy `requires`, with any fuel. So it covers
  claims in runs that never end, up to every point that they reach.
- **Which environments:** the source variables at that point. Variables that weren't assigned yet hold their default.
- **Never reached:** nothing is said, and nothing should be. F2 and F3 remain and need warnings, not theorems.
- **Not a tautology:** the file proves that a reached `prove false` gives `none`, also in a loop that never ends.
- **It adds to `source_sound`, and changes no meaning:** `runFn_le`, proved in the file without hypotheses, says that a
  checked run is either `none` or the run of `Source.lean`.

The statement itself is **not proved**. It was tested by evaluating it on accepted programs: 992 runs of the eight
examples and 153 of random programs, no `none`. In functions that weren't proved, 513 of 2,447 runs gave `none`, so the
test can fail.

*A way to prove it.* (1) Move `0 ≤ m` in `wp` to the start of the iteration. (2) Give core steps the same kind of check,
and extend `step_safe`, whose hypothesis already contains each claim. (3) Extend the simulation in `LowerSound.lean`:
`Spec.form_eval` (`LowerSpec.lean:397`) already relates a source claim to its core formula.

## 5. Review of `source_claims` (branch `claims`, `285153f`)

The author of the theorem asked for this, so as not to be its only reviewer. Statement, for an accepted `S` and
arguments as in `source_sound`: for all `n`, `runWith true S n i args ≠ broken`, and it equals `runFn S n i args`. An
audited run (`runWith true`) judges `requires` when a call starts, every `prove`, and an invariant before each
evaluation of the condition.

**Verdict.** The theorem is true to its description and isn't vacuous. It closes F1 for `prove`, invariants and
`requires` of called functions. SOUNDNESS.md draws one conclusion from it that the theorems don't give (G1).

**Compared with section 4.** Both quantify over the same runs, arguments and fuel, with the same environments and the
same meaning of `old`. For `prove`, invariants and `requires` at calls they say the same.

| | `source_claims` | Section 4 |
|---|---|---|
| Loop measures: at least 0, and smaller after each round | no, and SOUNDNESS.md says so | yes |
| Rank and measure at calls | no, and SOUNDNESS.md says so | yes |
| `ensures` when a call inside returns | no | yes |
| One evaluator for normal and audited runs | yes | no, a second one that needs an erasure lemma |
| Proved | yes | no |

So section 4 is stronger as a statement, and `source_claims` is the better design. It could take over the third line
cheaply (G1).

**G1 (low). `ensures` of inner calls doesn't follow from the stated theorems.** SOUNDNESS.md says: "Since `source_sound`
is about every function of `S`, every call inside of a run also returns what its function ensures." But `source_sound`
needs arguments that fit the parameters' types, and no statement says that the arguments of inner calls do. Take `f`
that calls `g(300)`, where `g` takes a byte and ensures `x <= 255`. The conclusions of `source_sound` and
`source_claims` hold for both functions, and the inner call still returns with a false `ensures` (`wide` in
`Attack.lean`). The real checker refuses this program, because core is type checked, so this is a gap in what is stated
and not a wrong verdict. *Suggestion:* let the audited run judge `argsFit` when a call starts and `ensures` when it
returns, or remove the sentence.

**G2 (information). Measures in the source can be replaced by anything.** `claims_redec` and `total_redec` in
`Attack.lean` prove it: for **every** function `g` on measures, a checker whose lowering replaces each loop measure `d`
by `g d` satisfies `source_claims` and `source_total` as they are stated. So a `while` with `decreases 5` could be
accepted. Termination stays proved. SOUNDNESS.md is open about this ("Nothing about the numbers that `decreases`
names").

**Wrong lowerings that were tried.** Each was made by changing the program before the real lowering. For each there is a
program with a false contract which the real `S.check` refuses and the changed one accepts, with a certificate:

| Wrong lowering | Refuted by |
|---|---|
| `old(x)` reads the current value | `source_claims` |
| Invariants of loops that contain a loop are dropped | `source_claims` |
| Invariants of inner loops are dropped | `source_claims` |
| `requires` of functions is dropped | `source_claims` |
| `prove` inside a `match` arm is dropped | `source_claims` |
| `prove` after an `if` that may return is dropped | `source_claims` |
| `ensures` is dropped | `source_sound` |
| Loop measures are dropped, or replaced by ones that work | nothing (G2) |
| `prove` after an unconditional `return` is dropped | nothing. The real checker accepts these too (F3) |

"Refuted" means that the theorem is false for that lowering, with this program as the counterexample, so no proof of it
can exist. This is more than that the present proof breaks, which is what `audit_test.sh` checks. More generally, what
is left is only what the definition of `runWith` doesn't judge, or what no run reaches.

**Vacuity.** With fuel `n` for which the run isn't finished, the theorem says that nothing reached *so far* is false,
and both sides are `timeout`. It isn't empty for runs that never end, because it holds for all `n`: `while true
invariant y == 0 { y = 1; }` is `timeout` with fuel 9 in a normal run, and in an audited run with fuel 1 and 2, but
`broken` with 3. `runWith_mono` keeps it `broken` for more. The examples in `Statements.lean` all return, so one like
this is worth adding. The first half, `≠ broken`, follows from the second, since a normal run is never `broken`. That
does no harm.

**Definitions read:** `runWith`, `judge`, `rounds`, `audit_run`, `Config.broken`, `wp_claims`, `verified_claims`, `Sim`,
`CallOk`, `Ctx.Rel.entry`, `judge_core`, `source_claims`. `Config.broken` names exactly the three kinds of contracts, at
the step that relies on them. In `Sim` and `CallOk`, `broken` in the source demands that core reaches such a step, so a
contract that is lost in core can't be hidden. `Ctx.Rel.entry` is what `old` needs. `Statements.lean` compiles against
the build of that branch.

**Text.** SOUNDNESS.md lists contracts that no run comes to "after a `return`, or in a branch that is never taken". The
third case is missing and is the most surprising one: after a call or a loop that never ends (F2). The manifest of the
evidence should name `decreases` in `not_covered`. The theorem doesn't cover the step from text to tree, so `claims.rs`
is still useful: a front end that loses a `prove` passes `source_claims`.

## 6. What was tried without finding a fault

- **Hand-written trees and certificates**, fed to `trothck`: false invariants, contracts and measures, dead code, wrong
  indices, extra and missing certificates, literals of 400 digits, lengths at 2^63-1 and 2^63. All refused, or accepted
  for a reason that the theorems allow.
- **Reader.** `--1`, `-`, `1-2`, `+1`, `1_0`, other digits, no-break spaces, form feeds, a byte order mark, invalid
  UTF-8, duplicate fields, trailing data: exit code 2. `-0` and `007` are read as 0 and 7. The front end prints only
  ASCII names.
- **Integers.** 7,818 boundary cases of all eight types (arithmetic, `MIN / -1`, remainders, casts, unbounded values in
  contracts) against Rust's checked operations: no difference in Lean or in `interp.rs`.
- **Order of evaluation and of faults.** 12 programs, as in LANGUAGE_SPEC, both interpreters.
- **Termination.** Ranks, mutual recursion, `old`, array measures, calls in loops: wrong measures were refused.
- **Random programs.** In 1,000, 557 functions were proved. 245 runs of them, no false claim.
- **Nesting.** Trees with 100,000 nested `seq` are read, checked for types and lowered. Three million nested parentheses
  give exit code 2, and 100,000 nested `not` in a claim are read and type checked. A stack of 1 MB made no difference, so a
  stack overflow was never provoked.

## 7. Open questions and what wasn't checked

- The proof scripts weren't read, only definitions and statements. `audit.sh`, `leanchecker` and the whole of `cargo
  test` weren't run.
- Lean's compiler and runtime are trusted without a test of our own that `S.check` compiled equals `S.check` in the
  kernel. Evaluating it with `decide +kernel` works for tiny programs (`spin_checks` in `Claims.lean`), so a comparison
  on small random programs is possible.
- `trothck check` takes 0.2 s for 10,000 nested `seq` and more than 20 s for 100,000, and a job that also lowered a
  million didn't finish in 3 minutes. The cause wasn't looked into. Such a program isn't verified, so this is about time
  only.
- What `troth` does after a real stack overflow in `trothck` is only read from the code (a signal is an error), not
  tried.
- The proofs on the branch `claims` weren't read line by line, and `audit.sh` wasn't run there.
- Is `partial` with an unsatisfiable `ensures` ever wanted? If not, `ensures { false }` deserves the warning that
  `requires { false }` has.
