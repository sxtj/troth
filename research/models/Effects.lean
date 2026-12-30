import Troth

/-! The theorems for a trace of events inside of the semantics, as statements only, see step 3 in docs/design/EFFECTS.md. To
check, in `formal/`: `lake env lean ../research/models/Effects.lean`. Step 1, a step function in a loop, was proved here
first and is now in `formal/Troth/Serve.lean`. `runIO` stands for the new `runWith`. -/

namespace Troth.Src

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
variable (post : Fn → List Val → Val → List Val → Trace → Trace → Prop)

def IoMono : Prop := ∀ W S n m, n ≤ m → ∀ i args t,
  (runIO false W S n i args t).2 <+: (runIO false W S m i args t).2 ∧
  ((runIO false W S n i args t).1 = .timeout ∨ runIO false W S m i args t = runIO false W S n i args t)

def IoSound : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args → ∀ n : Nat,
  t <+: (runIO false W S n i args t).2 ∧ during f args t (runIO false W S n i args t).2 ∧
  match (runIO false W S n i args t).1 with
  | .done v outs => v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧ post f args v outs t (runIO false W S n i args t).2
  | .fault _ => False
  | .broken => False
  | .timeout => True

def IoClaims : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args → ∀ n : Nat,
  (runIO true W S n i args t).1 ≠ .broken ∧ runIO true W S n i args t = runIO false W S n i args t

/-- The fuel may depend on the world. -/
def IoTotal : Prop := ∀ (S : Prog) (cs : List Cert), S.check cs = true → ∀ (i : Nat) (f : Fn), S[i]? = some f →
  f.dec.isSome = true → ∀ (W : World) (args : List Val) (t : Trace), argsFit args f.params = true → f.pre args →
  ∃ n v outs, (runIO false W S n i args t).1 = .done v outs ∧ v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧
    post f args v outs t (runIO false W S n i args t).2
end

end Troth.Src
