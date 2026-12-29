import Troth
/-!
A proposal, from research/reviews/FOUNDATIONS_AUDIT.md: what `prove`, `invariant`, `decreases` and the contracts of
called functions mean in a source program. Written for commit `558b6c4`. Not part of the build and not imported by anything. To check it:

    cd formal && lake env lean ../research/reviews/foundations/Claims.lean
-/
namespace Troth.Src.Audit

/-! Runs that look at every claim they reach. `none`: a claim was false. -/

def andThenC (o : Option Out) (k : Val → Env → Option Out) : Option Out :=
  match o with
  | some (.ok v env) => k v env
  | o => o

def testC (o : Option Out) (k : Bool → Env → Option Out) : Option Out :=
  andThenC o fun v env => match v.truth? with
    | some b => k b env
    | none => some (.fault .stuck)

/-- `inv` before every look at the condition; `0 ≤ m` when an iteration starts, a smaller `m` when it ends. -/
def rounds (c body : Env → Option Out) (inv : Env → Bool) (dec : Option (Env → Int)) : Nat → Env → Option Out
  | 0, _ => some .timeout
  | n + 1, env => if !inv env then none else
    testC (c env) fun b env =>
      if !b then some (.ok .unit env)
      else if dec.any (fun m => m env < 0) then none
      else andThenC (body env) fun _ env' =>
        if dec.any (fun m => m env ≤ m env') then none else rounds c body inv dec n env'

/-- Rank and measure of a call. -/
def claim (f : Fn) (args : List Val) : Option (Nat × Int) :=
  f.dec.map fun d => (d.1, (d.2.eval { vars := args, old := args }).toInt)

def allows : Option (Nat × Int) → Option (Nat × Int) → Bool
  | none, _ => true
  | some _, none => false
  | some (r, m), some (r', m') => r' < r || (r' == r && 0 ≤ m && m' < m)

/-- The body of `F`, called with `args`. -/
def run (S : Prog) (F : Fn) (args : List Val) (call : Nat → List Val → Option End) (n : Nat) : Exp → Env → Option Out
  | .unit, env => some (.ok .unit env)
  | .lit k, env => some (.ok (.int k) env)
  | .var x, env => some (.ok (env.get x) env)
  | .pair a b, env => andThenC (run S F args call n a env) fun v env => andThenC (run S F args call n b env) fun w env => some (.ok (.pair v w) env)
  | .fst a, env => andThenC (run S F args call n a env) fun v env => some (.ok v.fst env)
  | .snd a, env => andThenC (run S F args call n a env) fun v env => some (.ok v.snd env)
  | .inl _ a, env => andThenC (run S F args call n a env) fun v env => some (.ok (.inl v) env)
  | .inr _ a, env => andThenC (run S F args call n a env) fun v env => some (.ok (.inr v) env)
  | .case _ e p q a b, env => andThenC (run S F args call n e env) fun v env =>
    match v with
    | .inl v => run S F args call n a (p.write env v)
    | .inr v => run S F args call n b (q.write env v)
    | _ => some (.fault .stuck)
  | .prim p a, env => andThenC (run S F args call n a env) fun v env =>
    match p.eval v with
    | some (.ok w) => some (.ok w env)
    | some (.error f) => some (.fault f)
    | none => some (.fault .stuck)
  | .and a b, env => testC (run S F args call n a env) fun x env =>
    if x then testC (run S F args call n b env) fun y env => some (.ok (ofBool y) env) else some (.ok (ofBool false) env)
  | .or a b, env => testC (run S F args call n a env) fun x env =>
    if x then some (.ok (ofBool true) env) else testC (run S F args call n b env) fun y env => some (.ok (ofBool y) env)
  | .ite _ c a b, env => testC (run S F args call n c env) fun x env => if x then run S F args call n a env else run S F args call n b env
  | .seq a b, env => andThenC (run S F args call n a env) fun _ env => run S F args call n b env
  | .assign p a, env => andThenC (run S F args call n a env) fun v env => some (.ok .unit (p.write env v))
  | .store p a, env => andThenC (run S F args call n a env) fun v env =>
    match v, p.read env with
    | .pair (.int i) (.int e), .arr xs =>
      if inBounds xs i then some (.ok .unit (p.write env (.arr (setI xs i e)))) else some (.fault .bounds)
    | _, _ => some (.fault .stuck)
  | .loop c inv dec body, env =>
    rounds (run S F args call n c) (run S F args call n body) (fun env => (inv.eval { vars := env, old := args }).truth)
      (dec.map fun d env => (d.eval { vars := env, old := args }).toInt) n env
  | .ret _ a, env => andThenC (run S F args call n a env) fun v _ => some (.ret v)
  | .assert c, env => testC (run S F args call n c env) fun x env => if x then some (.ok .unit env) else some (.fault .assert)
  | .prove p, env => if (p.eval { vars := env, old := args }).truth then some (.ok .unit env) else none
  | .call g a, env => andThenC (run S F args call n a env) fun v env =>
    if (S[g]?).any fun G => !allows (claim F args) (claim G v.comps) then none
    else match call g v.comps with
    | none => none
    | some (.done w) => some (.ok w env)
    | some (.fault f) => some (.fault f)
    | some .timeout => some .timeout
  | .at _ a, env => run S F args call n a env

/-- `requires` when a call starts and `ensures` when it returns, also for the calls inside. -/
def runFn (S : Prog) : Nat → Nat → List Val → Option End
  | 0, _, _ => some .timeout
  | n + 1, i, args =>
    match S[i]? with
    | none => some (.fault .stuck)
    | some f =>
      if !(f.req.eval { vars := args, old := args }).truth then none
      else match run S f args (runFn S n) n f.body (f.entry args) with
      | none => none
      | some (.ok v _) | some (.ret v) => if (f.ens.eval { vars := args, old := args, result := v }).truth then some (.done v) else none
      | some (.fault e) => some (.fault e)
      | some .timeout => some .timeout

/-- **What to prove**, next to `source_sound`. Not proved yet. -/
def SourceClaims : Prop :=
  ∀ {S : Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Fn}, S[i]? = some f →
    ∀ {args : List Val}, Src.argsFit args f.params = true → f.pre args → ∀ n, runFn S n i args = some (Src.runFn S n i args)

/-! Without any hypothesis, a run that finds no false claim is the run of `Source.lean`. -/

def Le {α : Type} (a : Option α) (b : α) : Prop := a = none ∨ a = some b

theorem next_le {a b} {k : Val → Env → Option Out} {l : Val → Env → Out} (h : Le a b) (hk : ∀ v e, Le (k v e) (l v e)) :
    Le (andThenC a k) (b.andThen l) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases b <;> first | exact hk _ _ | exact .inr rfl

theorem test_le {a b} {k : Bool → Env → Option Out} {l : Bool → Env → Out} (h : Le a b) (hk : ∀ v e, Le (k v e) (l v e)) :
    Le (testC a k) (b.test l) := by
  refine next_le h fun v e => ?_
  cases v.truth? <;> first | exact hk _ _ | exact .inr rfl

theorem rounds_le {c body : Env → Option Out} {c' body' : Env → Out} {inv dec} (hc : ∀ e, Le (c e) (c' e)) (hb : ∀ e, Le (body e) (body' e)) :
    ∀ n e, Le (rounds c body inv dec n e) (Src.rounds c' body' n e)
  | 0, _ => .inr rfl
  | n + 1, e => by
    simp only [rounds, Src.rounds]
    split
    · exact .inl rfl
    · refine test_le (hc e) fun b e => ?_
      cases b
      · exact .inr rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
        split
        · exact .inl rfl
        · refine next_le (hb e) fun _ e' => ?_
          split
          · exact .inl rfl
          · exact rounds_le hc hb n e'

theorem run_le {S F args} {call : Nat → List Val → Option End} {call' : Nat → List Val → End} (h : ∀ f a, Le (call f a) (call' f a)) (n) :
    ∀ (x : Exp) (e : Env), Le (run S F args call n x e) (x.run call' n e) := by
  intro x
  induction x with
  | unit | lit | var => intro e; exact .inr rfl
  | prove p => intro e; simp only [run, Exp.run]; split <;> first | exact .inr rfl | exact .inl rfl
  | pair a b iha ihb => intro e; exact next_le (iha e) fun _ e => next_le (ihb e) fun _ _ => .inr rfl
  | fst a ih | snd a ih | inl _ a ih | inr _ a ih | assign _ a ih | ret _ a ih => intro e; exact next_le (ih e) fun _ _ => .inr rfl
  | «at» _ a ih => intro e; exact ih e
  | case t s p q a b ihs iha ihb =>
    intro e; refine next_le (ihs e) fun v e => ?_
    cases v <;> first | exact iha _ | exact ihb _ | exact .inr rfl
  | prim p a ih => intro e; refine next_le (ih e) fun v e => ?_; split <;> simp_all [Le]
  | and a b iha ihb =>
    intro e; refine test_le (iha e) fun v e => ?_
    cases v
    · exact .inr rfl
    · exact test_le (ihb e) fun _ _ => .inr rfl
  | or a b iha ihb =>
    intro e; refine test_le (iha e) fun v e => ?_
    cases v
    · exact test_le (ihb e) fun _ _ => .inr rfl
    · exact .inr rfl
  | ite t c a b ihc iha ihb => intro e; refine test_le (ihc e) fun v e => ?_; cases v <;> first | exact iha e | exact ihb e
  | seq a b iha ihb => intro e; exact next_le (iha e) fun _ e => ihb e
  | store p a ih => intro e; refine next_le (ih e) fun v e => ?_; split <;> (try split) <;> simp_all [Le]
  | loop c inv dec b ihc ihb => intro e; exact rounds_le ihc ihb n e
  | assert c ih => intro e; refine test_le (ih e) fun v e => ?_; cases v <;> exact .inr rfl
  | call g a ih =>
    intro e; refine next_le (ih e) fun v e => ?_
    split
    · exact .inl rfl
    · rcases h g v.comps with h | h <;> rw [h]
      · exact .inl rfl
      · cases call' g v.comps <;> exact .inr rfl

theorem runFn_le (S : Prog) : ∀ n i args, Le (runFn S n i args) (Src.runFn S n i args)
  | 0, _, _ => .inr rfl
  | n + 1, i, args => by
    simp only [runFn, Src.runFn]
    cases S[i]? with
    | none => exact .inr rfl
    | some f =>
      simp only []
      split
      · exact .inl rfl
      · rcases run_le (S := S) (F := f) (args := args) (runFn_le S n) n f.body (f.entry args) with h | h <;> rw [h]
        · exact .inl rfl
        · cases f.body.run (Src.runFn S n) n (f.entry args) <;> simp only [] <;> (try split) <;> first | exact .inr rfl | exact .inl rfl

/-! ## Examples -/

def fn (ens : Spec) (body : Exp) (ret : Src.Ty := .int 0 9) (dec : Option (Nat × Spec) := none) : Fn :=
  { name := "f", params := [], locals := [.int 0 9], ret, req := .lit 1, ens, dec, body }

-- `prove false` that is reached is found, one that isn't reached isn't.
example : runFn [fn (.lit 1) (.seq (.prove (.lit 0)) (.lit 7))] 5 0 [] = none := rfl
example : Src.runFn [fn (.lit 1) (.seq (.prove (.lit 0)) (.lit 7))] 5 0 [] = .done (.int 7) := rfl
example : runFn [fn (.lit 1) (.seq (.ret .unit (.lit 7)) (.prove (.lit 0)))] 5 0 [] = some (.done (.int 7)) := rfl
-- A false claim in a run that never ends is found too, with enough fuel.
example : runFn [fn (.lit 1) (.seq (.loop (.lit 1) (.cmp .lt (.var 0) (.lit 3)) none
    (.assign (.var 0) (.prim (.bin .add 0 9) (.pair (.var 0) (.lit 1))))) (.lit 0)) ] 9 0 [] = none := by decide
-- The meaning of a program doesn't depend on what `prove` says, so no theorem about `Src.runFn` can.
example (p q : Spec) (call n) : (Exp.prove p).run call n = (Exp.prove q).run call n := rfl

-- The checker accepts programs with false contracts for functions that never return.
def spin : Prog := [fn (.lit 0) (.call 0 .unit)]
def spinCert : List Cert := [.lin [(1, 1)]]
theorem spin_checks : spin.check spinCert = true := by decide +kernel
theorem spin_never_returns : ∀ n, Src.runFn spin n 0 [] = .timeout
  | 0 => rfl
  | n + 1 => by
    have := spin_never_returns n
    simp only [spin, fn] at this
    simp [Src.runFn, spin, fn, Exp.run, Out.andThen, Val.comps, this]
example : Src.Prog.check [] [] = true := rfl

end Troth.Src.Audit

#print axioms Troth.Src.Audit.runFn_le
#print axioms Troth.Src.Audit.spin_checks
#print axioms Troth.Src.Audit.spin_never_returns
