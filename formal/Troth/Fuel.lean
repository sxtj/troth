import Troth.Source

/-!
# Fuel only decides whether a run finishes, and an audit whether contracts matter

A run that finishes or faults with some fuel does the same with more. So a fault can't hide behind the fuel, and a
result doesn't depend on it. An audited run does what the program does, unless it finds a contract that is false.
-/

namespace Troth.Src

/-- The two ways in which a run can end early. -/
inductive Early where
  | broken | timeout

def Early.out : Early → Out
  | .broken => .broken
  | .timeout => .timeout
def Early.«end» : Early → End
  | .broken => .broken
  | .timeout => .timeout

variable {x : Early}

/-- `b` is what `a` was, unless `a` ended early. -/
def OutLe (x : Early) (a b : Out) : Prop := a = x.out ∨ b = a
@[inherit_doc OutLe] def EndLe (x : Early) (a b : End) : Prop := a = x.end ∨ b = a

theorem andThen_mono {a b : Out} {k l : Val → Env → Out} (h : OutLe x a b) (hk : ∀ v e, OutLe x (k v e) (l v e)) :
    OutLe x (a.andThen k) (b.andThen l) := by
  rcases h with rfl | rfl
  · cases x <;> exact .inl rfl
  · cases b <;> first | exact hk _ _ | exact .inr rfl

theorem test_mono {a b : Out} {k l : Bool → Env → Out} (h : OutLe x a b) (hk : ∀ v e, OutLe x (k v e) (l v e)) :
    OutLe x (a.test k) (b.test l) := by
  refine andThen_mono h fun v e => ?_
  cases v.truth? <;> first | exact hk _ _ | exact .inr rfl

/-- The second run has the same fuel and judges contracts the same way, but if the first one may time out, it can have
more fuel, and if the first one may find a false contract, it can let more contracts pass. -/
structure Allows (x : Early) (holds holds' : Spec → Env → Bool) (n m : Nat) : Prop where
  fuel : n = m ∨ x = .timeout ∧ n ≤ m
  holds : ∀ p e, holds' p e = holds p e ∨ x = .broken ∧ holds p e = false

theorem claim_mono {b b' : Bool} {o o' : Out} (h : b' = b ∨ x = .broken ∧ b = false) (ho : OutLe x o o') :
    OutLe x (if b then o else .broken) (if b' then o' else .broken) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · cases b'
    · exact .inr rfl
    · exact ho
  · exact .inl rfl

theorem rounds_mono {i i' : Env → Bool} {c c' b b' : Env → Out}
    (hi : ∀ e, i' e = i e ∨ x = .broken ∧ i e = false) (hc : ∀ e, OutLe x (c e) (c' e))
    (hb : ∀ e, OutLe x (b e) (b' e)) :
    ∀ {n m : Nat}, (n = m ∨ x = .timeout ∧ n ≤ m) → ∀ e, OutLe x (rounds i c b n e) (rounds i' c' b' m e)
  | 0, m, h, e => by
    rcases h with rfl | ⟨rfl, _⟩
    · exact .inr rfl
    · exact .inl rfl
  | n + 1, 0, h, e => by omega
  | n + 1, m + 1, h, e => by
    refine claim_mono (hi e) (test_mono (hc e) fun v e => ?_)
    cases v
    · exact .inr rfl
    · exact andThen_mono (hb e) fun _ e => rounds_mono hi hc hb (h.imp Nat.succ.inj fun h => ⟨h.1, Nat.le_of_succ_le_succ h.2⟩) e

theorem exp_mono {call call' : Nat → List Val → End} (h : ∀ f a, EndLe x (call f a) (call' f a))
    {holds holds' : Spec → Env → Bool} {n m : Nat} (ha : Allows x holds holds' n m) :
    ∀ (a : Exp) (e : Env), OutLe x (a.run call holds n e) (a.run call' holds' m e) := by
  intro a
  induction a with
  | unit | lit | var => intro e; exact .inr rfl
  | prove p => intro e; exact claim_mono (ha.holds p e) (.inr rfl)
  | pair a b ia ib => intro e; exact andThen_mono (ia e) fun _ e => andThen_mono (ib e) fun _ _ => .inr rfl
  | fst a ia | snd a ia | inl t a ia | inr t a ia | prim p a ia | assign p a ia | store p a ia | storeRow p w a ia | ret t a ia =>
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
  | loop c i d b ic ib => intro e; exact rounds_mono (ha.holds i) ic ib ha.fuel e
  | assert c ic => intro e; exact test_mono (ic e) fun _ _ => .inr rfl
  | call f a p ia =>
    intro e
    refine andThen_mono (ia e) fun v e => ?_
    cases p.check e with
    | some _ => exact .inr rfl
    | none =>
      rcases h f (v.comps ++ (p.read e).comps) with h | h <;> simp only [h]
      · cases x <;> exact .inl rfl
      · exact .inr rfl
  | «at» l a ia => intro e; exact ia e

theorem call_mono {f : Fn} {b b' : Bool} {p p' : Val → List Val → Bool} {o o' : Out} (h : b' = b ∨ x = .broken ∧ b = false)
    (hp : ∀ v outs, p' v outs = p v outs ∨ x = .broken ∧ p v outs = false) (ho : OutLe x o o') :
    EndLe x (if b then (o.toEnd f).only p else .broken) (if b' then (o'.toEnd f).only p' else .broken) := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · cases b'
    · exact .inr rfl
    · simp only [ite_true]
      rcases ho with rfl | rfl
      · cases x <;> exact .inl rfl
      · cases o'.toEnd f with
        | done v outs =>
          simp only [End.only]
          rcases hp v outs with h | ⟨rfl, h⟩ <;> rw [h]
          · exact .inr rfl
          · exact .inl rfl
        | _ => exact .inr rfl
  · exact .inl rfl

/-- More fuel never changes an outcome. -/
theorem runWith_mono {audit : Bool} {S : Prog} : ∀ {n m : Nat}, n ≤ m → ∀ f a,
    EndLe .timeout (runWith audit S n f a) (runWith audit S m f a)
  | 0, _, _, _, _ => .inl rfl
  | n + 1, m + 1, h, f, a => by
    simp only [runWith]
    cases S[f]? with
    | none => exact .inr rfl
    | some fd =>
      have h := Nat.le_of_succ_le_succ h
      exact call_mono (.inl rfl) (fun _ _ => .inl rfl) (exp_mono (runWith_mono h) ⟨.inr ⟨rfl, h⟩, fun _ _ => .inl rfl⟩ fd.body (fd.entry a))

theorem runFn_mono {S : Prog} {n m : Nat} (h : n ≤ m) (f : Nat) (a : List Val) :
    runFn S n f a = .timeout ∨ runFn S m f a = runFn S n f a :=
  runWith_mono h f a

/-- An audited run ends at a contract that is false, or does what the program does. -/
theorem audit_run {S : Prog} : ∀ (n f : Nat) (a : List Val), EndLe .broken (runWith true S n f a) (runFn S n f a)
  | 0, _, _ => .inr rfl
  | n + 1, f, a => by
    have pass : ∀ b, true = b ∨ Early.broken = .broken ∧ b = false := by simp
    simp only [runWith]
    cases S[f]? with
    | none => exact .inr rfl
    | some fd => exact call_mono (pass _) (fun _ _ => pass _) (exp_mono (audit_run n) ⟨.inl rfl, fun _ _ => pass _⟩ fd.body (fd.entry a))

end Troth.Src
