import Troth.LowerExp
import Troth.Total

/-!
# Lowered code does the same

`Exp.lower_run` says that the statement for an expression has the same outcome as the expression: the same value
and variables, the same result, the same fault, or no end. For the last one it says how long core runs at least.
-/

namespace Troth.Src

/-- After at least `n` steps, the machine is still running. -/
def Runs (P : Troth.Prog) (n : Nat) (c : Config) : Prop := ∃ m s k σ, n ≤ m ∧ runN P m c = .run s k σ

theorem Runs.zero {P : Troth.Prog} {s : Stmt} {k : Kont} {σ : Store} : Runs P 0 (.run s k σ) :=
  ⟨0, s, k, σ, Nat.le_refl 0, rfl⟩

theorem Runs.reach {P : Troth.Prog} {n : Nat} {c c' : Config} : Reaches P c c' → Runs P n c' → Runs P n c
  | ⟨i, h⟩, ⟨m, s, k, σ, hm, h'⟩ => ⟨i + m, s, k, σ, by omega, by rw [runN_add, h, h']⟩

theorem Runs.step {P : Troth.Prog} {n : Nat} {c c' : Config} (h : Troth.step P c = c') :
    Runs P n c' → Runs P (n + 1) c
  | ⟨m, s, k, σ, hm, h'⟩ => ⟨m + 1, s, k, σ, by omega, by rw [runN, h, h']⟩

theorem Runs.mono {P : Troth.Prog} {m n : Nat} {c : Config} (h : m ≤ n) : Runs P n c → Runs P m c
  | ⟨i, s, k, σ, hi, h'⟩ => ⟨i, s, k, σ, by omega, h'⟩

theorem runN_done (P : Troth.Prog) (rs : List Troth.Val) : ∀ n, runN P n (.done rs) = .done rs
  | 0 => rfl
  | n + 1 => runN_done P rs n
theorem runN_fault (P : Troth.Prog) (f : Fault) : ∀ n, runN P n (.fault f) = .fault f
  | 0 => rfl
  | n + 1 => runN_fault P f n

/-- A machine that stops within `n` steps isn't running after them. -/
theorem Runs.done {P : Troth.Prog} {n : Nat} {c : Config} {rs : List Troth.Val} (h : runN P n c = .done rs) :
    ¬ Runs P n c := by
  rintro ⟨m, s, k, σ, hm, h'⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [runN_add, h, runN_done] at h'
  simp at h'

/-- The machine comes to a contract that is false. -/
def Breaks (P : Troth.Prog) (c : Config) : Prop := ∃ c', Reaches P c c' ∧ c'.broken P

theorem Breaks.reach {P : Troth.Prog} {c c' : Config} (h : Reaches P c c') : Breaks P c' → Breaks P c
  | ⟨d, h1, h2⟩ => ⟨d, h.trans h1, h2⟩

theorem Breaks.step {P : Troth.Prog} {c c' : Config} (h : Troth.step P c = c') : Breaks P c' → Breaks P c :=
  Breaks.reach (.step h .refl)

/-- Started with `σ`, the statement `s` has the outcome `o`. If that is a value, then `Q` holds of it, the source
variables and the store. `T` says what the function returns in core, given its value and the source variables. Only an
audited run is `broken`. -/
def Sim (audit : Bool) (P : Troth.Prog) (T : Val → Env → List Troth.Val → Prop) (n : Nat) (o : Out) (Q : Val → Env → Store → Prop) (s : Stmt) (σ : Store) : Prop :=
  ∀ k, match o with
  | .ok v env => ∃ σ', Q v env σ' ∧ Reaches P (.run s k σ) (.run .skip k σ')
  | .ret v env => ∃ rs, T v env rs ∧ Reaches P (.run s k σ) (unwind rs k)
  | .fault f => Reaches P (.run s k σ) (.fault f)
  | .broken => audit = true ∧ Breaks P (.run s k σ)
  | .timeout => Runs P n (.run s k σ)

variable {P : Troth.Prog} {T : Val → Env → List Troth.Val → Prop} {n : Nat} {audit : Bool} {E : Store} {holds : Spec → Env → Bool}

theorem Sim.imp {o : Out} {Q R : Val → Env → Store → Prop} {s : Stmt} {σ : Store}
    (hQ : ∀ v env σ', Q v env σ' → R v env σ') (h : Sim audit P T n o Q s σ) : Sim audit P T n o R s σ := by
  intro k
  have h := h k
  cases o with
  | ok v env => obtain ⟨σ', h1, h2⟩ := h; exact ⟨σ', hQ _ _ _ h1, h2⟩
  | _ => exact h

/-- One step before. -/
theorem Sim.step {o : Out} {Q : Val → Env → Store → Prop} {s t : Stmt} {σ : Store}
    (hs : ∀ k, Troth.step P (.run s k σ) = .run t k σ) (h : Sim audit P T n o Q t σ) : Sim audit P T n o Q s σ := by
  intro k
  have h := h k
  cases o with
  | ok v env => obtain ⟨σ', h1, h2⟩ := h; exact ⟨σ', h1, .step (hs k) h2⟩
  | ret v env => obtain ⟨rs, h1, h2⟩ := h; exact ⟨rs, h1, .step (hs k) h2⟩
  | fault f => exact .step (hs k) h
  | broken => exact ⟨h.1, h.2.step (hs k)⟩
  | timeout => exact (Runs.step (hs k) h).mono (Nat.le_succ n)

theorem skip_stop (σ : Store) : ∀ m, runN P m (.run .skip .stop σ) = .run .skip .stop σ ∨
    runN P m (.run .skip .stop σ) = .fault .noReturn ∧ 0 < m
  | 0 => .inl rfl
  | m + 1 => .inr ⟨runN_fault P _ m, by omega⟩

theorem skip_ret (σ : Store) : ∀ m, runN P m (.run .skip (.seq (.ret 0 []) .stop) σ) ≠ .fault .noReturn
  | 0 | 1 | 2 => by simp [runN, Troth.step, evalArgs, unwind]
  | m + 3 => by
    show runN P m (.done []) ≠ _
    rw [runN_done]
    simp

/-- `skip` can only be the code of an expression that has a value and does nothing. -/
theorem Sim.skip_inv {o : Out} {Q : Val → Env → Store → Prop} {σ : Store} (h : Sim audit P T n o Q .skip σ) :
    (∃ v env, o = .ok v env ∧ Q v env σ) ∨ o = .timeout ∧ n = 0 := by
  have h1 := h .stop
  cases o with
  | ok v env =>
    obtain ⟨σ', h1, m, h2⟩ := h1
    rcases skip_stop (P := P) σ m with h3 | ⟨h3, _⟩ <;> rw [h3] at h2
    · simp only [Config.run.injEq, true_and] at h2
      subst h2
      exact .inl ⟨v, env, rfl, h1⟩
    · simp at h2
  | ret v env =>
    obtain ⟨_, _, m, h2⟩ := h1
    rcases skip_stop (P := P) σ m with h3 | ⟨h3, _⟩ <;> rw [h3] at h2 <;> simp [unwind] at h2
  | fault f =>
    obtain ⟨m, h2⟩ := h1
    rcases skip_stop (P := P) σ m with h3 | ⟨h3, _⟩ <;> rw [h3] at h2
    · simp at h2
    · simp only [Config.fault.injEq] at h2
      subst h2
      obtain ⟨m, h4⟩ := h (.seq (.ret 0 []) .stop)
      exact absurd h4 (skip_ret σ m)
  | broken =>
    obtain ⟨_, c, ⟨m, h2⟩, h4⟩ := h1
    rcases skip_stop (P := P) σ m with h3 | ⟨h3, _⟩ <;> rw [h3] at h2 <;> subst h2 <;> exact h4.elim
  | timeout =>
    obtain ⟨m, s, k, σ', hm, h2⟩ := h1
    rcases skip_stop (P := P) σ m with h3 | ⟨h3, h4⟩
    · cases m with
      | zero => exact .inr ⟨rfl, by omega⟩
      | succ m => rw [runN, show Troth.step P (.run .skip .stop σ) = .fault .noReturn from rfl, runN_fault] at h3; simp at h3
    · rw [h3] at h2; simp at h2

theorem Sim.seq {o : Out} {Q R : Val → Env → Store → Prop} {s t : Stmt} {σ : Store} {f : Val → Env → Out}
    (h : Sim audit P T n o Q s σ) (h' : ∀ v env σ', Q v env σ' → Sim audit P T n (f v env) R t σ') :
    Sim audit P T n (o.andThen f) R (.seq s t) σ := by
  intro k
  have h := h (.seq t k)
  have h0 : Troth.step P (.run (.seq s t) k σ) = .run s (.seq t k) σ := rfl
  cases o with
  | ok v env =>
    obtain ⟨σ', h1, h2⟩ := h
    have h3 := h' v env σ' h1 k
    have h4 : Reaches P (.run (.seq s t) k σ) (.run t k σ') := .step h0 (h2.trans (.step rfl .refl))
    simp only [Out.andThen]
    cases hf : f v env with
    | ok w env' => rw [hf] at h3; obtain ⟨σ₂, h5, h6⟩ := h3; exact ⟨σ₂, h5, h4.trans h6⟩
    | ret w env' => rw [hf] at h3; obtain ⟨rs, h5, h6⟩ := h3; exact ⟨rs, h5, h4.trans h6⟩
    | fault e => rw [hf] at h3; exact h4.trans h3
    | broken => rw [hf] at h3; exact ⟨h3.1, h3.2.reach h4⟩
    | timeout => rw [hf] at h3; exact h3.reach h4
  | ret v env => obtain ⟨rs, h1, h2⟩ := h; exact ⟨rs, h1, .step h0 h2⟩
  | fault f => exact .step h0 h
  | broken => exact ⟨h.1, h.2.step h0⟩
  | timeout => exact (Runs.step h0 h).mono (Nat.le_succ n)

theorem Stmt.then_eq (s t : Stmt) : s = .skip ∧ s.then t = t ∨ s ≠ .skip ∧ t = .skip ∧ s.then t = s ∨
    s.then t = .seq s t := by
  unfold Stmt.then
  split
  · exact .inl ⟨rfl, rfl⟩
  · next h => exact .inr (.inl ⟨h, rfl, rfl⟩)
  · exact .inr (.inr rfl)

theorem Sim.then {o : Out} {Q R : Val → Env → Store → Prop} {s t : Stmt} {σ : Store} {f : Val → Env → Out}
    (h : Sim audit P T n o Q s σ) (h' : ∀ v env σ', Q v env σ' → Sim audit P T n (f v env) R t σ') :
    Sim audit P T n (o.andThen f) R (s.then t) σ := by
  rcases Stmt.then_eq s t with ⟨rfl, he⟩ | ⟨_, rfl, he⟩ | he <;> rw [he]
  · rcases h.skip_inv with ⟨v, env, rfl, h1⟩ | ⟨rfl, rfl⟩
    · exact h' v env σ h1
    · exact fun _ => Runs.zero
  · intro k
    have h := h k
    cases o with
    | ok v env =>
      obtain ⟨σ', h1, h2⟩ := h
      simp only [Out.andThen]
      rcases (h' v env σ' h1).skip_inv with ⟨w, env', h3, h4⟩ | ⟨h3, rfl⟩ <;> rw [h3]
      · exact ⟨σ', h4, h2⟩
      · exact Runs.zero
    | _ => exact h
  · exact h.seq h'

/-- For statements that always go through. -/
theorem then_reaches {s t : Stmt} {σ σ' : Store} {c : Kont → Config} (hs : s ≠ .skip)
    (h : ∀ k, Reaches P (.run s k σ) (.run .skip k σ')) (h' : ∀ k, Reaches P (.run t k σ') (c k)) (k : Kont) :
    Reaches P (.run (s.then t) k σ) (c k) := by
  rcases Stmt.then_eq s t with ⟨rfl, _⟩ | ⟨_, rfl, he⟩ | he
  · exact absurd rfl hs
  · rw [he]; exact (h k).trans (h' k)
  · rw [he]; exact .step rfl ((h (.seq t k)).trans (.step rfl (h' k)))

theorem then_fault {s t : Stmt} {σ : Store} {f : Fault} (hs : s ≠ .skip)
    (h : ∀ k, Reaches P (.run s k σ) (.fault f)) (k : Kont) : Reaches P (.run (s.then t) k σ) (.fault f) := by
  rcases Stmt.then_eq s t with ⟨rfl, _⟩ | ⟨_, rfl, he⟩ | he
  · exact absurd rfl hs
  · rw [he]; exact h k
  · rw [he]; exact .step rfl (h (.seq t k))

/-! ## Assignments -/

theorem AExp.eval_set {σ : Store} {x : Var} {v : Troth.Val} : ∀ {e : AExp}, e.reads x = false →
    e.eval (σ.set x v) = e.eval σ := by
  intro e
  induction e with
  | lit n => intro _; rfl
  | var y =>
    intro h
    simp only [AExp.reads, beq_eq_false_iff_ne] at h
    simp only [AExp.eval, Store.get_set, ite_eq_right (Ne.symm h)]
  | bin op lo hi a b iha ihb | idx a b iha ihb =>
    intro h
    simp only [AExp.reads, Bool.or_eq_false_iff] at h
    simp only [AExp.eval, iha h.1, ihb h.2]
  | cast lo hi a iha | len a iha => intro h; simp only [AExp.eval, iha h]

theorem evalArgs_set {σ : Store} {x : Var} {v : Troth.Val} : ∀ {es : List AExp}, (es.all fun e => !e.reads x) = true →
    evalArgs (σ.set x v) es = evalArgs σ es
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [evalArgs, AExp.eval_set h.1, evalArgs_set h.2]

theorem assigns_run {l : Nat} : ∀ {xs : List Var} {es : List AExp} {s : Stmt} {σ : Store}, assigns l xs es = some s →
    (∀ vs, evalArgs σ es = .ok vs → ∀ k, Reaches P (.run s k σ) (.run .skip k (σ.setMany xs vs))) ∧
    ∀ f, evalArgs σ es = .error f → ∀ k, Reaches P (.run s k σ) (.fault f)
  | [], [], s, σ, h => by
    simp only [assigns, Option.some.injEq] at h
    subst h
    exact ⟨fun vs _ k => .refl, fun f h => by simp [evalArgs] at h⟩
  | x :: xs, e :: es, s, σ, h => by
    simp only [assigns, Option.ite_none_right_eq_some, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨hr, s', h, rfl⟩ := h
    constructor
    · intro vs hv
      obtain ⟨v, ws, rfl, h1, h2⟩ := evalArgs_cons hv
      refine then_reaches (by simp) (σ' := σ.set x v) (fun k => .step (by simp [Troth.step, h1]) .refl) ?_
      exact (assigns_run h).1 ws (by rw [evalArgs_set hr, h2])
    · intro f hf
      cases h1 : e.eval σ with
      | error g =>
        simp only [evalArgs, h1, bind, Except.bind, Except.error.injEq] at hf
        subst hf
        exact then_fault (by simp) fun k => .step (by simp [Troth.step, h1]) .refl
      | ok v =>
        refine then_reaches (by simp) (σ' := σ.set x v) (fun k => .step (by simp [Troth.step, h1]) .refl) ?_
        refine (assigns_run h).2 f ?_
        rw [evalArgs_set hr]
        simp only [evalArgs, h1, bind, Except.bind] at hf
        cases h2 : evalArgs σ es with
        | error g => simpa [h2] using hf
        | ok ws => simp [h2] at hf
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [assigns] at h

theorem Code.assign_run {l : Nat} {xs : List Var} {c : Code} {s : Stmt} {σ : Store} (h : c.assign l xs = some s) :
    (∀ vs, c.eval σ = .ok vs → ∀ k, Reaches P (.run s k σ) (.run .skip k (σ.setMany xs vs))) ∧
    ∀ f, c.eval σ = .error f → ∀ k, Reaches P (.run s k σ) (.fault f) := by
  cases c with
  | vals es => exact assigns_run h
  | cond b =>
    simp only [Code.assign] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next x =>
    subst h
    simp only [Code.eval]
    cases hb : b.eval σ with
    | error f =>
      refine ⟨by simp [Except.map], ?_⟩
      intro g hg k
      simp only [Except.map, Except.error.injEq] at hg
      subst hg
      exact .step (by simp [Troth.step, hb]) .refl
    | ok v =>
      refine ⟨?_, by simp [Except.map]⟩
      intro vs hv k
      simp only [Except.map, Except.ok.injEq] at hv
      subst hv
      exact .step (by simp only [Troth.step, hb]; rfl) .refl

theorem clear_run {l : Nat} : ∀ {xs : List Var} {ts : List Troth.Ty} {σ : Store}, xs.length = ts.length → ∀ k,
    Reaches P (.run (clear l xs ts) k σ) (.run .skip k (σ.setMany xs (ts.map Troth.Ty.default)))
  | [], [], _, _, _ => .refl
  | x :: xs, .int _ _ :: ts, _, h, k =>
    then_reaches (by simp) (fun _ => .step rfl .refl) (fun k => clear_run (by simpa using h) k) k
  | x :: xs, .arr _ _ :: ts, _, h, k =>
    then_reaches (by simp) (fun _ => .step rfl .refl) (fun k => clear_run (by simpa using h) k) k

/-! ## Arrays from their elements -/

theorem ints_leaves : ∀ {v : Val} {t : Ty}, t.ints = true → v.like t = true →
    ∃ ns, v.ints? = some ns ∧ v.leaves t = ns.map .int := by
  intro v
  induction v with
  | unit => intro t _ _; exact ⟨[], rfl, by simp [Val.leaves]⟩
  | pair a b _ ihb =>
    intro t h hv
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at hv
    next s t =>
    cases s <;> simp only [Ty.ints, Bool.false_eq_true] at h
    obtain ⟨m, rfl⟩ := Val.like_int hv.1
    obtain ⟨ns, h1, h2⟩ := ihb h hv.2
    exact ⟨m :: ns, by simp [Val.ints?, h1], by simp [Val.leaves, h2]⟩
  | _ => intro t h hv; cases t <;> simp_all [Val.like, Ty.ints]

theorem set_mid (xs : List Int) (y z : Int) (zs : List Int) :
    setI (xs ++ y :: zs) xs.length z = xs ++ z :: zs := by
  simp only [setI, show ¬ (xs.length : Int) < 0 by omega, ite_false, Int.toNat_natCast]
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero]

theorem stores_run {l : Nat} {x : Var} : ∀ {ys : List Var} {ns ms zs : List Int} {σ : Store},
    x ∉ ys → reads σ ys = ns.map .int → zs.length = ns.length → σ.get x = .arr (ms ++ zs) →
    ∃ σ', Same σ' (σ.set x (.arr (ms ++ ns))) ∧
      ∀ k, Reaches P (.run (stores l x ms.length ys) k σ) (.run .skip k σ')
  | [], ns, ms, zs, σ, _, hr, hl, hx => by
    simp only [reads, List.map_nil, List.nil_eq, List.map_eq_nil_iff] at hr
    subst hr
    simp only [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    refine ⟨σ, ?_, fun k => .refl⟩
    intro y
    rw [Store.get_set]
    split
    · next h => rw [h, hx]
    · rfl
  | y :: ys, [], _, _, _, _, hr, _, _ => by simp [reads] at hr
  | y :: ys, n :: ns, ms, [], _, _, _, hl, _ => by simp at hl
  | y :: ys, n :: ns, ms, z :: zs, σ, hn, hr, hl, hx => by
    simp only [List.mem_cons, not_or] at hn
    simp only [reads, List.map_cons, List.cons.injEq] at hr
    have hget : ∀ w, w ≠ x → (σ.set x (.arr (ms ++ n :: zs))).get w = σ.get w := by
      intro w hw; rw [Store.get_set, ite_eq_right hw]
    obtain ⟨σ', h1, h2⟩ := stores_run (ys := ys) (ns := ns) (ms := ms ++ [n]) (zs := zs) (l := l) (x := x)
      (σ := σ.set x (.arr (ms ++ n :: zs))) hn.2
      (by rw [← hr.2]; exact List.map_congr_left fun w hw => hget w fun h => hn.2 (h ▸ hw))
      (by simpa using hl) (by rw [Store.get_set, ite_eq_left rfl]; simp)
    refine ⟨σ', ?_, ?_⟩
    · intro w
      rw [h1 w]
      simp only [Store.get_set, List.append_assoc, List.singleton_append]
      split <;> rfl
    · rw [List.length_append, List.length_singleton] at h2
      refine then_reaches (by simp) (fun k => .step ?_ .refl) h2
      have hb : inBounds (ms ++ z :: zs) ms.length = true := by
        simp [inBounds]; omega
      simp only [Troth.step, AExp.eval, hr.1, Res.int, hx, hb, ite_true, set_mid]

theorem Prim.stmt_run {l : Nat} {ys xs : List Var} {t u : Ty} {p : Prim} {s : Stmt} {σ : Store} {v : Val}
    (h : p.stmt l ys t xs = some s) (hu : p.ty t = some u) (hv : v.like t = true) (hr : reads σ ys = v.leaves t) :
    (∃ w, p.eval v = some (.ok w) ∧ w.like u = true ∧ ∃ σ', Same σ' (σ.setMany xs (w.leaves u)) ∧
      ∀ k, Reaches P (.run s k σ) (.run .skip k σ')) ∨
    (∃ f, p.eval v = some (.error f) ∧ ∀ k, Reaches P (.run s k σ) (.fault f)) := by
  have simple : p.code (ys.map .var) t >>= (·.assign l xs) = some s →
      (∃ w, p.eval v = some (.ok w) ∧ w.like u = true ∧ ∃ σ', Same σ' (σ.setMany xs (w.leaves u)) ∧
        ∀ k, Reaches P (.run s k σ) (.run .skip k σ')) ∨
      (∃ f, p.eval v = some (.error f) ∧ ∀ k, Reaches P (.run s k σ) (.fault f)) := by
    intro h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨_, h1⟩ := Prim.code_ok hc hu hv (by rw [evalArgs_vars, hr]) (kinds_vars hv hr)
    rcases h1 with ⟨w, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · exact .inl ⟨w, h1, h2, _, fun _ => rfl, (Code.assign_run h).1 _ h3⟩
    · exact .inr ⟨f, h1, (Code.assign_run h).2 _ h3⟩
  cases p with
  | fill lo hi =>
    simp only [Prim.stmt] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next e n _ _ _ _ x =>
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨a, b, rfl, ha, hb⟩ := Val.like_pair hv
    obtain ⟨i, rfl⟩ := Val.like_int ha
    obtain ⟨j, rfl⟩ := Val.like_int hb
    simp only [reads, List.map_cons, List.map_nil, Val.leaves, List.cons_append, List.nil_append, List.cons.injEq,
      and_true] at hr
    simp only [Prim.eval]
    split
    · next hj =>
      refine .inl ⟨_, rfl, rfl, _, fun _ => rfl, fun k => .step ?_ .refl⟩
      simp only [Troth.step, AExp.eval, hr.1, hr.2, Res.int, bind, Except.bind, hj, ite_true, Val.leaves, Store.setMany]
    · next hj =>
      refine .inr ⟨_, rfl, fun k => .step ?_ .refl⟩
      simp only [Troth.step, AExp.eval, hr.1, hr.2, Res.int, bind, Except.bind, hj]
      rfl
  | collect lo hi =>
    simp only [Prim.stmt] at h
    split at h <;> try simp only [reduceCtorEq] at h
    next y ys x =>
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_cons, not_or, Option.some.injEq] at h
    obtain ⟨⟨⟨hi, hx⟩, _⟩, rfl⟩ := h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨ns, h1, h2⟩ := ints_leaves hi hv
    rw [h2] at hr
    cases ns with
    | nil => simp [reads] at hr
    | cons m ns =>
      simp only [reads, List.map_cons, List.cons.injEq] at hr
      refine .inl ⟨.arr (m :: ns), by simp [Prim.eval, h1], rfl, ?_⟩
      have hl : ns.length = ys.length := by simpa using (congrArg List.length hr.2).symm
      obtain ⟨σ', h3, h4⟩ := stores_run (P := P) (l := l) (x := x) (ys := ys) (ns := ns) (ms := [m])
        (zs := List.replicate ns.length m) (σ := σ.set x (.arr (m :: List.replicate ns.length m))) hx.2
        (by rw [← hr.2]; exact List.map_congr_left fun w hw => by
              rw [Store.get_set, ite_eq_right (show w ≠ x from fun h => hx.2 (h ▸ hw))])
        (by simp) (by rw [Store.get_set, ite_eq_left rfl]; rfl)
      refine ⟨σ', ?_, ?_⟩
      · intro w
        rw [h3 w]
        simp only [Val.leaves, Store.setMany, Store.get_set, List.singleton_append]
        split <;> rfl
      · refine then_reaches (by simp) (fun k => .step ?_ .refl) h4
        simp only [Troth.step, AExp.eval, hr.1, Res.int, hl,
          show ((ys.length : Int) + 1).toNat = ys.length + 1 by omega, List.replicate_succ]
  | _ => exact simple h

/-! ## Expressions -/

/-- The first core variable after the source variables. -/
def Ctx.limit (C : Ctx) : Nat := C.base + widths C.Γ

/-- Variables for a value of type `t`, taken before `m`. -/
structure Dest (C : Ctx) (t : Ty) (xs : List Var) (m : Nat) : Prop where
  distinct : distinct xs = true
  length : xs.length = t.width
  range : ∀ x : Nat, x ∈ xs → C.limit ≤ x ∧ x < m

/-- Nothing changed between the source variables and `m`, except for `xs`. -/
def Keeps (C : Ctx) (m : Nat) (xs : List Var) (σ σ' : Store) : Prop :=
  ∀ y : Nat, C.limit ≤ y → y < m → y ∉ xs → σ'.get y = σ.get y

/-- `xs` hold the value, and the source variables are in the store. -/
def Done (C : Ctx) (E : Store) (t : Ty) (xs : List Var) (m : Nat) (σ : Store) (v : Val) (env : Env) (σ' : Store) : Prop :=
  v.like t = true ∧ reads σ' xs = v.leaves t ∧ C.Rel E env σ' ∧ Keeps C m xs σ σ'

theorem Keeps.trans {C : Ctx} {m m' : Nat} {xs ys : List Var} {σ₁ σ₂ σ₃ : Store} (h : Keeps C m xs σ₁ σ₂)
    (h' : Keeps C m' ys σ₂ σ₃) (hm : m ≤ m') : Keeps C m (xs ++ ys) σ₁ σ₃ := by
  intro y h1 h2 h3
  simp only [List.mem_append, not_or] at h3
  rw [h' y h1 (by omega) h3.2, h y h1 h2 h3.1]

theorem Rel.setMany {C : Ctx} {env : Env} {σ : Store} {xs : List Var} {vs : List Troth.Val}
    (h : ∀ x : Nat, x ∈ xs → C.limit ≤ x) (R : C.Rel E env σ) : C.Rel E env (σ.setMany xs vs) := by
  refine ⟨R.len, fun x t hx => ⟨(R.var x t hx).1, ?_⟩, fun y hy => ?_⟩
  case refine_2 =>
    rw [Store.get_setMany_of_not_mem fun h' => ?_, R.entry y hy]
    have := h y h'
    simp only [Ctx.limit] at this
    omega
  rw [reads_setMany_of_not_mem, (R.var x t hx).2]
  intro (y : Nat) hy hy'
  have := (slots_lt hx y hy).2
  have := h y hy'
  simp only [Ctx.limit] at this
  omega

theorem Done.of_setMany {C : Ctx} {t : Ty} {xs : List Var} {m : Nat} {σ σ₁ σ₂ : Store} {v : Val} {env : Env}
    (D : Dest C t xs m) (hv : v.like t = true) (R : C.Rel E env σ₁) (K : Keeps C m [] σ σ₁)
    (h : Same σ₂ (σ₁.setMany xs (v.leaves t))) : Done C E t xs m σ v env σ₂ := by
  refine ⟨hv, ?_, (Rel.setMany (fun x hx => (D.range x hx).1) R).same fun y => (h y).symm, ?_⟩
  · rw [h.reads, reads_setMany D.distinct (by rw [D.length, Val.width hv])]
  · intro y h1 h2 h3
    rw [h y, Store.get_setMany_of_not_mem h3, K y h1 h2 (by simp)]

theorem Dest.unit {C : Ctx} {xs : List Var} {m : Nat} (D : Dest C .unit xs m) : xs = [] :=
  List.length_eq_zero_iff.mp D.length

theorem Done.unit {C : Ctx} {xs : List Var} {m : Nat} {σ σ' : Store} {env : Env}
    (D : Dest C .unit xs m) (R : C.Rel E env σ') (K : Keeps C m [] σ σ') : Done C E .unit xs m σ .unit env σ' := by
  rw [D.unit]
  exact ⟨rfl, rfl, R, K⟩

/-- `rs` are the parts of `v` and of the final values of the `&mut` parameters. -/
def Ctx.Returns (C : Ctx) (v : Val) (env : Env) (rs : List Troth.Val) : Prop :=
  ∃ ys t, C.outs.slots C = some (ys, t) ∧ v.like C.ret = true ∧ (C.outs.read env).like t = true ∧
    rs = v.leaves C.ret ++ (C.outs.read env).leaves t

/-- The state is `σ`, and the variables hold what the function returns. -/
theorem Ctx.returns {C : Ctx} {v : Val} {env : Env} {σ : Store} {es : List AExp} {ys : List Var} {t u : Ty}
    (hp : C.outs.slots C = some (ys, t)) (hv : v.like u = true) (hl : u.like C.ret = true)
    (he : evalArgs σ es = .ok (v.leaves u)) (R : C.Rel E env σ) :
    ∃ rs, C.Returns v env rs ∧ evalArgs σ (es ++ ys.map .var) = .ok rs := by
  obtain ⟨h1, h2, _⟩ := Place.slots_read R hp
  refine ⟨_, ⟨ys, t, hp, Val.like_like hv hl, h1, rfl⟩, ?_⟩
  rw [evalArgs_append, he, evalArgs_vars, h2, Val.leaves_like hv hl]
  rfl

theorem evalArgs_error {σ : Store} {es fs : List AExp} {e : Fault} (h : evalArgs σ es = .error e) :
    evalArgs σ (es ++ fs) = .error e := by
  rw [evalArgs_append, h]
  rfl

/-- What `low` has to do for an expression that runs as `run`. -/
def Low.Ok (audit : Bool) (C : Ctx) (E : Store) (P : Troth.Prog) (n : Nat) (run : Env → Out) (low : Low) : Prop :=
  ∀ {t : Ty} {xs : List Var} {m m' : Temps} {s : Stmt}, low t xs m = some (s, m') → C.limit ≤ m.next →
    Dest C t xs m.next → m.next ≤ m'.next ∧
      ∀ {env : Env} {σ : Store}, C.Rel E env σ → Sim audit P C.Returns n (run env) (Done C E t xs m.next σ) s σ

theorem alloc_dest {C : Ctx} {m : Temps} {t : Ty} (h : C.limit ≤ m.next) :
    Dest C t (m.alloc t).1 (m.alloc t).2.next := by
  refine ⟨distinct_range' _ _, by simp [Temps.alloc], ?_⟩
  intro x hx
  simp only [Temps.alloc, List.mem_range'_1] at hx ⊢
  omega

theorem atoms_run {C : Ctx} {run : Env → Out} {a : Exp} {low : Low} {m m' : Temps} {s : Stmt} {xs : List Var} {t : Ty}
    (ok : low.Ok audit C E P n run) (h : atoms C a low m = some (s, xs, t, m')) (hm : C.limit ≤ m.next) :
    m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store}, C.Rel E env σ → Sim audit P C.Returns n (run env)
      (fun v env σ' => v.like t = true ∧ reads σ' xs = v.leaves t ∧ C.Rel E env σ' ∧ Keeps C m.next [] σ σ') s σ := by
  simp only [atoms, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨t', _, ⟨s', m₁⟩, h, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := ok h (by simp only [Temps.alloc]; omega) (alloc_dest hm)
  refine ⟨by simp only [Temps.alloc] at h1 ⊢; omega, fun R => (h2 R).imp ?_⟩
  rintro v env' σ' ⟨h3, h4, h5, h6⟩
  refine ⟨h3, h4, h5, fun y hy hy' _ => h6 y hy (by simp only [Temps.alloc]; omega) ?_⟩
  simp only [Temps.alloc, List.mem_range'_1]
  omega

theorem operand_run {C : Ctx} {call : Nat → List Val → End} {a : Exp} {low : Low} {m m' : Temps} {s : Stmt}
    {es : List AExp} {t : Ty} (ok : low.Ok audit C E P n (a.run call holds n)) (h : operand C a low m = some (s, es, t, m'))
    (hm : C.limit ≤ m.next) :
    m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store} {f : Val → Env → Out} {R : Val → Env → Store → Prop} {u : Stmt},
      C.Rel E env σ →
      (∀ v env' σ', v.like t = true → evalArgs σ' es = .ok (v.leaves t) → C.Rel E env' σ' → Keeps C m.next [] σ σ' →
        Sim audit P C.Returns n (f v env') R u σ') →
      (∀ σ' e, Kinds σ' es t.leaves → evalArgs σ' es = .error e → ∀ k, Reaches P (.run u k σ') (.fault e)) →
      Sim audit P C.Returns n ((a.run call holds n env).andThen f) R (s.then u) σ := by
  simp only [operand] at h
  split at h
  · next es' t' hc ht =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, ?_⟩
    intro env σ f R u rel ok' bad
    obtain ⟨hk, h⟩ := Exp.code_run rel call holds n a hc ht
    rcases h with ⟨v, h1, h2, h3⟩ | ⟨e, h1, h3⟩ <;> rw [h1]
    · exact ok' v env σ h2 h3 rel fun _ _ _ _ => rfl
    · exact bad σ e hk h3
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s', xs, t', m₁⟩, h, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := atoms_run ok h hm
    refine ⟨h1, ?_⟩
    intro env σ f R u rel ok' _
    refine (h2 rel).then ?_
    rintro v env' σ' ⟨h3, h4, h5, h6⟩
    exact ok' v env' σ' h3 (by rw [evalArgs_vars, h4]) h5 h6

theorem arguments_run {C : Ctx} {call : Nat → List Val → End} {a : Exp} {low : Low} {p : Place} {m m' : Temps} {s : Stmt}
    {es : List AExp} {t : Ty} (ok : low.Ok audit C E P n (a.run call holds n)) (h : arguments C a low p m = some (s, es, t, m'))
    (hm : C.limit ≤ m.next) :
    m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store} {f : Val → Env → Out} {R : Val → Env → Store → Prop} {u : Stmt},
      C.Rel E env σ →
      (∀ v env' σ', v.like t = true → evalArgs σ' es = .ok (v.leaves t) → C.Rel E env' σ' → Keeps C m.next [] σ σ' →
        Sim audit P C.Returns n (f v env') R u σ') →
      (∀ σ' e, Kinds σ' es t.leaves → evalArgs σ' es = .error e → ∀ k, Reaches P (.run u k σ') (.fault e)) →
      Sim audit P C.Returns n ((a.run call holds n env).andThen f) R (s.then u) σ := by
  unfold arguments at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s', xs, t', m₁⟩, h, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨h1, h2⟩ := atoms_run ok h hm
    refine ⟨h1, ?_⟩
    intro env σ f R u rel ok' _
    refine (h2 rel).then ?_
    rintro v env' σ' ⟨h3, h4, h5, h6⟩
    exact ok' v env' σ' h3 (by rw [evalArgs_vars, h4]) h5 h6
  · exact operand_run ok h hm

theorem condition_run {C : Ctx} {call : Nat → List Val → End} {a : Exp} {low : Low} {m m' : Temps} {s : Stmt}
    {b : BExp} (ok : low.Ok audit C E P n (a.run call holds n)) (h : condition C a low m = some (s, b, m'))
    (hm : C.limit ≤ m.next) :
    m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store} {f : Bool → Env → Out} {R : Val → Env → Store → Prop} {u : Stmt},
      C.Rel E env σ →
      (∀ x env' σ', b.eval σ' = .ok x → C.Rel E env' σ' → Keeps C m.next [] σ σ' → Sim audit P C.Returns n (f x env') R u σ') →
      (∀ σ' e, b.eval σ' = .error e → ∀ k, Reaches P (.run u k σ') (.fault e)) →
      Sim audit P C.Returns n ((a.run call holds n env).test f) R (s.then u) σ := by
  simp only [condition] at h
  split at h <;> try simp only [reduceCtorEq] at h
  next lo hi ht =>
  split at h
  · next b' hb =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨c, hc, hb⟩ := hb
    refine ⟨Nat.le_refl _, ?_⟩
    intro env σ f R u rel ok' bad
    rcases cond_run (Exp.code_run rel call holds n a hc ht) hb with ⟨k, h1, h2⟩ | ⟨e, h1, h2⟩ <;> rw [h1]
    · exact ok' _ env σ h2 rel fun _ _ _ _ => rfl
    · exact bad σ e h2
  · simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s', xs, t', m₁⟩, h, h'⟩ := h
    have ht' : t' = .int lo hi := by
      simp only [atoms, ht, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, _, _, _, rfl, _⟩ := h
      rfl
    subst ht'
    split at h' <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h'
    next heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    obtain ⟨rfl, rfl, rfl⟩ := h'
    obtain ⟨h1, h2⟩ := atoms_run ok h hm
    refine ⟨h1, ?_⟩
    intro env σ f R u rel ok' _
    refine (h2 rel).then ?_
    rintro v env' σ' ⟨h3, h4, h5, h6⟩
    obtain ⟨k, rfl⟩ := Val.like_int h3
    simp only [reads, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at h4
    exact ok' _ env' σ' (by simp [BExp.eval, h4, Res.int, bind, Except.bind]) h5 h6

/-- What `f` returns in core. -/
def Fn.leaves (f : Fn) (v : Val) (outs : List Val) : List Troth.Val :=
  v.leaves f.ret ++ (tuple outs).leaves (tupleTy f.refs)

/-- Calls in core do what `call` says, or take at least `n` steps. -/
def CallOk (audit : Bool) (S : Prog) (P : Troth.Prog) (call : Nat → List Val → End) (n : Nat) : Prop :=
  ∀ (f : Nat) (fd : Fn) (v : Val), S[f]? = some fd → v.like (tupleTy fd.params) = true →
    match call f v.comps with
    | .done w outs => (w.like fd.ret = true ∧ (tuple outs).like (tupleTy fd.refs) = true) ∧
        ∀ l xs es σ k, evalArgs σ es = .ok (v.leaves (tupleTy fd.params)) → xs.length = (fd.leaves w outs).length →
          Reaches P (.run (.call l xs f es) k σ) (.run .skip k (σ.setMany xs (fd.leaves w outs)))
    | .fault e => ∀ l xs es σ k, evalArgs σ es = .ok (v.leaves (tupleTy fd.params)) → Reaches P (.run (.call l xs f es) k σ) (.fault e)
    | .broken => audit = true ∧ ∀ l xs es σ k, evalArgs σ es = .ok (v.leaves (tupleTy fd.params)) → Breaks P (.run (.call l xs f es) k σ)
    | .timeout => ∀ l xs es σ k, evalArgs σ es = .ok (v.leaves (tupleTy fd.params)) → Runs P n (.run (.call l xs f es) k σ)

theorem loop_run {C : Ctx} {call : Nat → List Val → End} {c body : Exp} {b : BExp} {low : Low} {m m₁ m' : Temps}
    {s : Stmt} {l : Nat} {I : Form} {d : Option Term} {ys : List Var} {t : Ty}
    (hc : condition C c (fun _ _ _ => none) m = some (.skip, b, m₁)) (ok : low.Ok audit C E P n (body.run call holds n))
    (h : atoms C body low m₁ = some (s, ys, t, m')) (hm : C.limit ≤ m.next) {inv : Env → Bool}
    (hinv : ∀ {env σ}, C.Rel E env σ → inv env = false → audit = true ∧ ¬ I.holds σ) :
    m.next ≤ m'.next ∧ ∀ j, j ≤ n → ∀ {env : Env} {σ : Store}, C.Rel E env σ →
      Sim audit P C.Returns j (rounds inv (c.run call holds n) (body.run call holds n) j env)
        (fun v env' σ' => v = .unit ∧ C.Rel E env' σ' ∧ Keeps C m.next [] σ σ') (.while l b I d s) σ := by
  simp only [condition] at hc
  split at hc <;> try simp only [reduceCtorEq] at hc
  next lo hi ht =>
  split at hc
  case h_2 => simp [atoms, bind] at hc
  next b' hb =>
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hc
  obtain ⟨rfl, rfl⟩ := hc
  simp only [Option.bind_eq_some_iff] at hb
  obtain ⟨cc, hcc, hb⟩ := hb
  obtain ⟨h1, h2⟩ := atoms_run ok h hm
  refine ⟨h1, ?_⟩
  intro j
  induction j with
  | zero => intro _ _ _ _ _; exact Runs.zero
  | succ j ih =>
    intro hj env σ rel k
    simp only [rounds]
    cases hi : inv env
    · exact ⟨(hinv rel hi).1, _, .refl, (hinv rel hi).2⟩
    simp only [ite_true]
    rcases cond_run (Exp.code_run rel call holds n c hcc ht) hb with ⟨i, h3, h4⟩ | ⟨e, h3, h4⟩ <;> rw [h3]
    · simp only [Out.test, Out.andThen, Val.truth?_int]
      cases hi : i != 0 <;> rw [hi] at h4
      · exact ⟨σ, ⟨rfl, rel, fun _ _ _ _ => rfl⟩, .step (by simp [Troth.step, h4]) .refl⟩
      · have h0 : Troth.step P (.run (.while l b' I d s) k σ) =
            .run s (.seq (.while l b' I d s) k) σ := by simp [Troth.step, h4]
        have h5 := h2 rel (.seq (.while l b' I d s) k)
        simp only [ite_true]
        cases ho : body.run call holds n env with
        | ok v env₁ =>
          rw [ho] at h5
          obtain ⟨σ₁, ⟨_, _, rel₁, keep⟩, h6⟩ := h5
          have h7 : Reaches P (.run s (.seq (.while l b' I d s) k) σ) (.run (.while l b' I d s) k σ₁) :=
            h6.trans (.step rfl .refl)
          have h8 := ih (by omega) rel₁ k
          simp only []
          cases hr : rounds inv (c.run call holds n) (body.run call holds n) j env₁ with
          | ok w env₂ =>
            rw [hr] at h8
            obtain ⟨σ₂, ⟨h9, h10, h11⟩, h12⟩ := h8
            exact ⟨σ₂, ⟨h9, h10, by simpa using keep.trans h11 (Nat.le_refl _)⟩, .step h0 (h7.trans h12)⟩
          | ret w env₂ => rw [hr] at h8; obtain ⟨rs, h9, h10⟩ := h8; exact ⟨rs, h9, .step h0 (h7.trans h10)⟩
          | fault e => rw [hr] at h8; exact .step h0 (h7.trans h8)
          | broken => rw [hr] at h8; exact ⟨h8.1, (h8.2.reach h7).step h0⟩
          | timeout => rw [hr] at h8; exact Runs.step h0 (h8.reach h7)
        | ret v env₁ => rw [ho] at h5; obtain ⟨rs, h6, h7⟩ := h5; exact ⟨rs, h6, .step h0 h7⟩
        | fault e => rw [ho] at h5; exact .step h0 h5
        | broken => rw [ho] at h5; exact ⟨h5.1, h5.2.step h0⟩
        | timeout => rw [ho] at h5; exact (Runs.step h0 h5).mono (by omega)
    · exact .step (by simp [Troth.step, h4]) .refl

end Troth.Src
