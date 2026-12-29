# Effects

Status: a proposal, 2026-12-28. Nothing here is implemented, and only its author has reviewed it. Keys such as
`tan2019cakeml` refer to [REFERENCES.bib](../../research/REFERENCES.bib). [What was read](#what-was-read) says how much of
each source was opened. **Inference** marks a conclusion of mine that no source and no proof backs.

## Recommendation

**First, run a verified step function in a loop, and leave `Source.lean` as it is.** The program is a function
`step(state, input) -> (state, output)`. A small trusted runner reads some input, checks `requires`, calls `step`, writes the
output and starts over. The contract of `step` then holds for every output that was ever written, also if the program
never ends. This follows from `source_sound` by a short induction, proved in
[Effects.lean](../../research/models/Effects.lean). Capabilities come second,
as `&mut` parameters, once those exist. A trace of events inside the semantics comes last, and only if writing
programs as step functions turns out to hurt.

## Where we are

| Effect | Today | Proposal |
|---|---|---|
| Output, input | `main` gets its arguments from the command line, and its result is printed at the end | The runner |
| Allocation | Arrays are values. `[x; n]` faults only if `n` isn't between 0 and 2^63 - 1. Running out of memory is outside of every theorem | No effect in signatures. Native code gets an outcome "out of resources" ([NATIVE_CODE.md](NATIVE_CODE.md)) |
| Nontermination | `dec` in the tree. `troth prove` reports `total` or `partial` | Keep it. Nothing depends on a `partial` function being total, so it needs no type |
| Capabilities | None | Values that only the runner can create, passed as parameters |

The last point on nontermination is where Troth is simpler than F\*. There, programs are also the logic, so the effect `Dv` has
to keep looping code away from proofs (`web_fstarbook`). In Troth, contracts can't call `fn`s, so a loop can't prove anything.

## Step 1: a step function and a runner

```troth
struct State { seen: u64 }
spec fn valid(s: State) -> bool { s.seen <= 1000000 }
spec fn upper(b: u8) -> u8 { if 97 <= b && b <= 122 { b - 32 } else { b } }

fn step(s: State, input: [u8]) -> (State, [u8])
    requires { valid(s) }
    ensures {
        valid(result.0), result.1.len() == input.len(),
        forall i in 0..input.len(): result.1[i] == upper(input[i]),
    }
{ .. }

/// Never runs. If it verifies, `step` may be called again after every call.
fn step_link(s: State, a: [u8], b: [u8]) requires { valid(s) }
{ let (t, _x) = step(s, a); let (_u, _y) = step(t, b); }
```

Today's `troth prove` verifies this file: 23 of 23 obligations with the body written out. Without `valid(result.0)` in
`ensures`, `step_link` fails, as it should. A filter that reads everything first and then writes everything is the case with
one call.

**What the runner does.** It gives `step` one chunk of bytes, or an event such as "end of input" as an `enum`. It writes the
bytes that come back. If a program needs more than bytes, its output is an `enum` of commands (print, open, send), and the
runner carries them out and gives the answers as inputs. Decoding stays in Troth, where it can be verified.

**The theorem.** `serve` calls `runFn` once for each input, after it has checked the types and evaluated `requires`:

```lean
def serve (S : Prog) (i : Nat) (f : Fn) (n : Nat) : Val → List Val → List Val × Stop

/-- `ys` are outputs that the contract of `f` allows, call by call. -/
inductive Allowed (f : Fn) : Val → List Val → List Val → Prop where
  | nil {s xs} : Allowed f s xs []
  | step {s x v xs ys} : f.pre [s, x] → v.hasTy f.ret = true → f.post [s, x] v → Allowed f (v.nth 0) xs ys →
      Allowed f s (x :: xs) (v.nth 1 :: ys)

theorem serve_sound (h : S.check cs = true) (hf : S[i]? = some f) (n : Nat) (xs : List Val) (s : Val) :
    Allowed f s xs (serve S i f n s xs).1 ∧ ∀ e, (serve S i f n s xs).2 ≠ .fault e
theorem serve_total (h : S.check cs = true) (hf : S[i]? = some f) (hd : f.dec.isSome = true) (xs : List Val) (s : Val) :
    ∃ n, ∀ m, n ≤ m → (serve S i f m s xs).2 ≠ .timeout
```

Both are **proved in [Effects.lean](../../research/models/Effects.lean)**, with only `propext`, `Classical.choice` and
`Quot.sound`. Nobody but its author has reviewed it. Definitions and proofs have about 80 lines.

- **Servers.** The statement is about every finite list of inputs, so it covers each moment of a run that never ends.
- **Dialogue.** An input may depend on earlier outputs. Whatever the outside world answers, the inputs so far are some list, and
  the theorem holds for all of them (inference).
- **`step_link`** should make the check of `requires` at run time unnecessary. I proved a single step of this from
  `source_claims` (`link_sound` in [Link.lean](../../research/models/Link.lean), about 40 lines): after a call, `requires` holds for the next one. This is for a simplified
  body, without the extra `seq`, `unit` and positions that the real tree has. Not proved: the induction to "`serve` never
  refuses", which also needs that `requires` of `step` implies that of `step_link`, for every input.

**What it doesn't say.** `Allowed` relates one state to the next. A claim about the whole history, such as "the sum of all
payments equals the sum of all receipts", holds only if the state carries the sum. The runner itself is trusted: that it
reads and writes the right bytes, in order, and passes the state on. "The output was written" means that the runner asked the
operating system.

## Step 2: capabilities as `&mut` parameters

```troth
fn report(out: &mut Out, line: [u8])
    ensures {
        final(out).len() == old(out).len() + line.len(),
        forall i in 0..old(out).len(): final(out)[i] == old(out)[i],
        forall i in 0..line.len(): final(out)[old(out).len() + i] == line[i],
    }
{ write(&mut out, line); }
```

`Out` is a type that only the runner can create, and whose only operation is to append. Troth has no globals and no closures, so
**a function without such a parameter can't write**. The parameter list is the row of effects, and `needs` in the roadmap would be
another way to write it. `fails` is a result `enum`. This rests on
`MUTABLE_REFERENCES.md` (branch `design-mutref`, not merged here): `Out` is an array that is copied in and out.

`write` faults, or needs a `requires`, when the array gets longer than `maxLen`; the example leaves this out. What has to
change: source and core get an operation that appends, the lowering and its proof a case for it, and the logic a term with
lemmas for length and elements. The type of `runFn` and the form of the theorems stay. What is missing: the value of `out`
exists only when the run ends. A native program would write at once, so somebody has to prove that this looks the same, and
nothing is said about a run that doesn't end. Step 3 has both.

## Step 3: a trace in the semantics

`Exp` gets `read` and `write`, and a run carries the events so far. The outside world is a function of these events, and the
theorems hold for every such function whose answers have the type that is read (`W.fits S` below). CakeML's semantics does
this with an oracle in its FFI state (`tan2019cakeml`).

```lean
inductive Event | read (v : Val) | write (v : Val)
abbrev Trace := List Event            -- oldest first
abbrev World := Trace → Val           -- the next answer, given everything that happened

runIO : Bool → World → Prog → Nat → Nat → List Val → Trace → End × Trace      -- in place of `runWith`
```

The trace stands **beside** `End` and not inside `.done`. So a fault and a run without fuel have one too, and this doesn't
collide with the `.done v outs` that `&mut` needs. The theorems become (these statements elaborate without `W.fits`; nothing
about them is proved):

```lean
-- runFn_mono: with more fuel, the trace can only grow, and a run that ended stays the same.
n ≤ m → (runIO false W S n i args t).2 <+: (runIO false W S m i args t).2 ∧
  ((runIO false W S n i args t).1 = .timeout ∨ runIO false W S m i args t = runIO false W S n i args t)

-- source_sound, for all n and all W with `W.fits S`, or a wrong answer to `read` would be a fault.
-- `during` is new: what the function promises about the trace at any moment.
t <+: (runIO false W S n i args t).2 ∧ during f args t (runIO false W S n i args t).2 ∧
  match (runIO false W S n i args t).1 with
  | .done v => v.hasTy f.ret = true ∧ post f args v t (runIO false W S n i args t).2
  | .fault _ => False | .broken => False | .timeout => True

-- source_claims: an audited run is never `broken` and has the same trace.
(runIO true W S n i args t).1 ≠ .broken ∧ runIO true W S n i args t = runIO false W S n i args t

-- source_total: the fuel may depend on the world.
∀ W, W.fits S → ∃ n v, (runIO false W S n i args t).1 = .done v ∧ post f args v t (runIO false W S n i args t).2
```

Without `during`, `source_sound` says nothing about the output of a program that is still running, and so nothing about a server.
It is the expensive part: every `write` gets an obligation, loop invariants have to mention the trace, and contracts need a
type for traces. The logic has only integers and arrays of integers, so a trace would have to be encoded as an array.
Core changes everywhere: `Config`, `step`, `wp`, `Kont.safe`, `SymExec`, `Erasure`, `Total` and the simulation in `LowerRun`.

## Compared with others

| System | What it does | For us |
|---|---|---|
| **F\*, Low\*** | An effect is part of a computation's type. Low\* has an effect `Stack` for code that frees everything it allocated. The paper says that allocation "may cause a (fatal) error as it runs out of memory" (`protzenko2017lowstar`) | Even there, memory exhaustion is outside of the model. We don't have the higher-order logic that user-defined effects need |
| **Dafny** | `print` isn't tracked unless `--track-print-effects` is on. `decreases *` admits a loop that may not end. Input comes through `{:extern}` methods, whose contracts are assumed (`web_dafnyeffects`) | An assumed contract for each outside function is a hole of its own. One runner is a single one |
| **Verus** | Outside functions get assumed contracts with `external_body`. `--no-cheating` rejects them outside of code that is marked as trusted. Executable loops need `decreases` unless an attribute turns that off, which the guide calls a lint and no guarantee (`web_verusexec`) | As for Dafny. A way to demand `total` is worth copying. Ours is a theorem, `source_total` |
| **Koka** | Rows such as `<div,exn,ndet>` in function types (`web_kokabook`) | Rows pay off with higher-order functions. Troth has none, so a parameter says as much (inference) |
| **Interaction Trees** | A program is a coinductive tree of events and continuations, without fuel. Traces are its finite paths (`xia2019itrees`) | Elegant, but it would replace the semantics with fuel that all of our proofs use. `step` is one node of such a tree (inference) |
| **CakeML, Pancake** | A clock, an oracle for foreign calls, and a trace. The clocked function must be monotone "from the clock to partial FFI traces" (`tan2019cakeml`). Pancake's correctness theorem compares I/O events (`zhao2025pancake`) | The model for step 3 |

## Effort

Lines, not days, because I have no basis for days. The measure is what earlier commits changed in `formal/`: enums +643 −183
(`4dadc57`), joins +304 −133 (`558b6c4`), contracts inside of functions +415 −194 (`bace4b0`).

| Step | Guess | Why |
|---|---|---|
| 1, theorems | 120 lines, and more for the rest of `step_link` | Counted in the models |
| 1, runner | 60–120 lines in `Main.lean`, 100 in `troth`, a few tests | The loop around `drive` and `fd.req.tryEval` that `trothck run` already has |
| 2, after `&mut` | 200–400 lines in `formal/` | One operation in source and core, one term and a few lemmas. Similar to `permutation`, which I didn't measure |
| 3 | 1,500–3,000 lines in `formal/` | Two to four times the largest commit above, because core and its logic change and not only the lowering. A weak guess |

## Risks

- **Programs inside out.** A parser that wants more input in the middle of a loop has to store where it was. For event loops,
  filters and the planned matching engine this is the natural shape. For long dialogues it isn't.
- **Speed.** Both interpreters are slow and refuse arrays above 10,000 elements. Until there is native code, step 1 is for small
  inputs. The run-time check of `requires` costs time as well, for example for "this array is sorted".
- **More trusted code.** The runner. It should be a command of its own, so that `trothck check` doesn't grow.
- **A `partial` step can hang.** The runner should refuse one unless a flag allows it.

## What would change this recommendation

- The matching engine, or another real program, becomes much harder to write as a step function. Then step 2, and 3 for servers.
- Somebody needs a proved claim about the whole output of a run that never ends, and can't keep what it needs in the state.
- Core changes anyway for another reason, such as concurrency. Then a trace should go in at the same time.

## Open questions

1. Is the runner part of `trothck` (Lean, slow, close to the theorem) or of `troth` (Rust, faster, further away)? I propose
   Lean first.
2. Does every program with a runner need `step_link`, or is the check at run time enough? I propose the check, and a warning
   without the link.
3. How does a program end by itself: with a field in its output, or a variant `Stop`?

## What was read

| Source | Read | Used for |
|---|---|---|
| `tan2019cakeml` | §2.2 to 2.4; searched the rest for "oracle" and "resource" | Oracle, traces, monotone clock |
| `zhao2025pancake` | §2.2 and §2.3, arXiv version | I/O events in a compiler theorem |
| `xia2019itrees` | §1, start of §7 on traces, arXiv v2 | Interaction Trees |
| `protzenko2017lowstar` | Parts of §2 on `Stack` and `create`, found by searching, arXiv v6 | Low\* |
| `web_fstarbook` | "Computational Effects" and the first half of "Divergence" | F\*, `Dv` |
| `web_dafnyeffects` | Searched for `decreases *`, `extern` and print effects, and read those paragraphs; the conditions on `Main` | Dafny |
| `web_verusexec` | "Termination of exec functions", "Assumptions and trusted components" | Verus |
| `web_kokabook` | The paragraphs on effect types | Koka |

No tool or proof from these works was run.
