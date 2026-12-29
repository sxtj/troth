import Troth.Source

/-!
# Fuel only decides whether a run finishes

A run that finishes or faults with some fuel does the same with more. So a fault can't hide behind the fuel, and a
result doesn't depend on it.
-/

namespace Troth.Src

/-- `b` is what `a` was, unless `a` ran out of fuel. -/
def OutLe (a b : Out) : Prop := a = .timeout ∨ b = a
@[inherit_doc OutLe] def EndLe (a b : End) : Prop := a = .timeout ∨ b = a

theorem andThen_mono {a b : Out} {k l : Val → Env → Out} (h : OutLe a b) (hk : ∀ v e, OutLe (k v e) (l v e)) :
    OutLe (a.andThen k) (b.andThen l) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases b <;> first | exact hk _ _ | exact .inr rfl

theorem test_mono {a b : Out} {k l : Bool → Env → Out} (h : OutLe a b) (hk : ∀ v e, OutLe (k v e) (l v e)) :
    OutLe (a.test k) (b.test l) := by
  refine andThen_mono h fun v e => ?_
  cases v.truth? <;> first | exact hk _ _ | exact .inr rfl

theorem rounds_mono {c c' b b' : Env → Out} (hc : ∀ e, OutLe (c e) (c' e))
    (hb : ∀ e, OutLe (b e) (b' e)) :
    ∀ {n m : Nat}, n ≤ m → ∀ e, OutLe (rounds c b n e) (rounds c' b' m e)
  | 0, _, _, _ => .inl rfl
  | n + 1, m + 1, h, e => by
    refine test_mono (hc e) fun v e => ?_
    cases v
    · exact .inr rfl
    · exact andThen_mono (hb e) fun _ e => rounds_mono hc hb (Nat.le_of_succ_le_succ h) e

theorem exp_mono {call call' : Nat → List Val → End} (h : ∀ f a, EndLe (call f a) (call' f a))
    {n m : Nat} (hn : n ≤ m) :
    ∀ (x : Exp) (e : Env), OutLe (x.run call n e) (x.run call' m e) := by
  intro x
  induction x with
  | unit | lit | var | prove => intro e; exact .inr rfl
  | pair a b ia ib => intro e; exact andThen_mono (ia e) fun _ e => andThen_mono (ib e) fun _ _ => .inr rfl
  | fst a ia | snd a ia | inl t a ia | inr t a ia | prim p a ia | assign p a ia | store p a ia | ret t a ia =>
    intro e; exact andThen_mono (ia e) fun _ _ => .inr rfl
  | and a b ia ib | or a b ia ib =>
    intro e
    refine test_mono (ia e) fun v e => ?_
    cases v <;> first | exact .inr rfl | exact test_mono (ib e) fun _ _ => .inr rfl
  | ite t c a b ic ia ib =>
    intro e
    refine test_mono (ic e) fun v e => ?_
    cases v
    · exact ib e
    · exact ia e
  | seq a b ia ib => intro e; exact andThen_mono (ia e) fun _ e => ib e
  | case t x p q a b ix ia ib =>
    intro e
    refine andThen_mono (ix e) fun v e => ?_
    cases v <;> first | exact ia _ | exact ib _ | exact .inr rfl
  | loop c i d b ic ib => intro e; exact rounds_mono ic ib hn e
  | assert c ic => intro e; exact test_mono (ic e) fun _ _ => .inr rfl
  | call f a ia =>
    intro e
    refine andThen_mono (ia e) fun v e => ?_
    rcases h f v.comps with h | h <;> simp only [h]
    · exact .inl rfl
    · exact .inr rfl
  | «at» l a ia => intro e; exact ia e

/-- More fuel never changes an outcome. -/
theorem runFn_mono {S : Prog} : ∀ {n m : Nat}, n ≤ m → ∀ f a, EndLe (runFn S n f a) (runFn S m f a)
  | 0, _, _, _, _ => .inl rfl
  | n + 1, m + 1, h, f, a => by
    simp only [runFn]
    cases S[f]? with
    | none => exact .inr rfl
    | some fd =>
      have h := Nat.le_of_succ_le_succ h
      have := exp_mono (runFn_mono (S := S) h) h fd.body (fd.entry a)
      rcases this with h | h <;> simp only [h]
      · exact .inl rfl
      · exact .inr rfl

end Troth.Src
