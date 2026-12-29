import Troth

/-! A verified step function in a loop, see docs/design/EFFECTS.md. To check, in `formal/`:
`lake env lean ../research/models/Effects.lean`. Compiles at commit `8bedcd4`,
before `&mut` parameters gave runs final values. -/

namespace Troth.Src

/-! Step 1: a loop around `runFn`. Nothing in `formal/` changes. -/

inductive Stop where
  | finished
  | refused
  | fault (f : Fault)
  | timeout
  deriving DecidableEq

/-- Calls `f` once for each input. `f` takes a state and an input, and returns a new state and an output. The loop
evaluates `requires` before each call, and stops if it is false. -/
def serve (S : Prog) (i : Nat) (f : Fn) (n : Nat) : Val → List Val → List Val × Stop
  | _, [] => ([], .finished)
  | s, x :: xs =>
    if argsFit [s, x] f.params && (f.req.eval { vars := [s, x], old := [s, x] }).truth then
      match runFn S n i [s, x] with
      | .done v => let r := serve S i f n (v.nth 0) xs; (v.nth 1 :: r.1, r.2)
      | .fault e => ([], .fault e)
      | .broken => ([], .fault .stuck)
      | .timeout => ([], .timeout)
    else ([], .refused)

/-- `ys` are outputs that the contract of `f` allows, call by call. -/
inductive Allowed (f : Fn) : Val → List Val → List Val → Prop where
  | nil {s xs} : Allowed f s xs []
  | step {s x v xs ys} : f.pre [s, x] → v.hasTy f.ret = true → f.post [s, x] v → Allowed f (v.nth 0) xs ys →
      Allowed f s (x :: xs) (v.nth 1 :: ys)

theorem serve_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (n : Nat) : ∀ (xs : List Val) (s : Val),
    Allowed f s xs (serve S i f n s xs).1 ∧ ∀ e, (serve S i f n s xs).2 ≠ .fault e
  | [], s => ⟨.nil, by simp [serve]⟩
  | x :: xs, s => by
    simp only [serve]
    split
    next hc =>
      simp only [Bool.and_eq_true] at hc
      have hs := source_sound h hf hc.1 (show f.pre [s, x] from hc.2) n
      cases hr : runFn S n i [s, x] with
      | done v =>
        rw [hr] at hs
        obtain ⟨h1, h2⟩ := serve_sound h hf n xs (v.nth 0)
        exact ⟨.step hc.2 hs.1 hs.2 h1, h2⟩
      | fault e => rw [hr] at hs; exact hs.elim
      | broken => rw [hr] at hs; exact hs.elim
      | timeout => exact ⟨.nil, by simp⟩
    next => exact ⟨.nil, by simp⟩

/-- With a measure on `f`, enough fuel gets through every finite list of inputs. -/
theorem serve_total {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hd : f.dec.isSome = true) : ∀ (xs : List Val) (s : Val), ∃ n, ∀ m, n ≤ m → (serve S i f m s xs).2 ≠ .timeout
  | [], s => ⟨0, by simp [serve]⟩
  | x :: xs, s => by
    by_cases hc : (argsFit [s, x] f.params && (f.req.eval { vars := [s, x], old := [s, x] }).truth) = true
    · have hc' := hc
      simp only [Bool.and_eq_true] at hc'
      obtain ⟨n, v, hv, _⟩ := source_total h hf hd hc'.1 (show f.pre [s, x] from hc'.2)
      obtain ⟨k, hk⟩ := serve_total h hf hd xs (v.nth 0)
      refine ⟨max n k, fun m hm => ?_⟩
      have hr : runFn S m i [s, x] = .done v := by
        rcases runFn_mono (S := S) (show n ≤ m by omega) i [s, x] with h1 | h1
        · rw [hv] at h1; simp at h1
        · rw [h1, hv]
      simp only [serve, hc, ite_true, hr]
      exact hk m (by omega)
    · exact ⟨0, fun m _ => by simp [serve, hc]⟩

/-! Step 2: a trace inside of the semantics. Statements only. `runIO` stands for the new `runWith`. -/

inductive Event where
  | read (v : Val)
  | write (v : Val)

/-- What happened so far, oldest first. -/
abbrev Trace := List Event

/-- The outside world: its next answer, given everything that happened. -/
abbrev World := Trace → Val

section
variable (runIO : Bool → World → Prog → Nat → Nat → List Val → Trace → End × Trace)
-- What the function promises about the trace on entry and now, whenever somebody looks.
variable (during : Fn → List Val → Trace → Trace → Prop)
-- `ensures`, which may now mention both traces.
variable (post : Fn → List Val → Val → Trace → Trace → Prop)

def IoMono : Prop := ∀ W S n m, n ≤ m → ∀ i args t,
  (runIO false W S n i args t).2 <+: (runIO false W S m i args t).2 ∧
  ((runIO false W S n i args t).1 = .timeout ∨ runIO false W S m i args t = runIO false W S n i args t)

def IoSound : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args → ∀ n : Nat,
  t <+: (runIO false W S n i args t).2 ∧ during f args t (runIO false W S n i args t).2 ∧
  match (runIO false W S n i args t).1 with
  | .done v => v.hasTy f.ret = true ∧ post f args v t (runIO false W S n i args t).2
  | .fault _ => False
  | .broken => False
  | .timeout => True

def IoClaims : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args → ∀ n : Nat,
  (runIO true W S n i args t).1 ≠ .broken ∧ runIO true W S n i args t = runIO false W S n i args t

/-- The fuel may depend on the world. -/
def IoTotal : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  f.dec.isSome = true → ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args →
  ∃ n v, (runIO false W S n i args t).1 = .done v ∧ post f args v t (runIO false W S n i args t).2
end

#print axioms serve_sound
#print axioms serve_total
end Troth.Src
