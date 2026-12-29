import Troth.LowerSpec

/-!
# Values, variables and expressions without statements

How a source value is laid out in core variables, and why an expression that `Exp.code` accepts has the same
outcome in both languages.
-/

namespace Troth.Src

/-! ## Values -/

/-- What the variables for a value of this type hold if there is no value. -/
def Ty.zeros (t : Ty) : List Troth.Val := t.leaves.map Troth.Ty.default

/-- What the variables for this value hold if it has the type `t`. -/
def Val.leaves (t : Ty) (v : Val) : List Troth.Val :=
  match v, t with
  | .unit, _ => []
  | .int n, _ => [.int n]
  | .arr xs, _ => [.arr xs]
  | .pair v w, .pair a b => v.leaves a ++ w.leaves b
  | .inl v, .sum a b => .int 0 :: (v.leaves a ++ b.zeros)
  | .inr v, .sum a b => .int 1 :: (a.zeros ++ v.leaves b)
  | _, _ => []

/-- Has the type, except for ranges. -/
def Val.like : Val → Ty → Bool
  | .unit, .unit | .int _, .int _ _ | .arr _, .arr _ _ => true
  | .pair v w, .pair a b => v.like a && w.like b
  | .inl v, .sum a _ => v.like a
  | .inr v, .sum _ b => v.like b
  | _, _ => false

theorem Val.like_unit {v : Val} (h : v.like .unit = true) : v = .unit := by cases v <;> simp_all [Val.like]
theorem Val.like_int {v : Val} {lo hi : Int} (h : v.like (.int lo hi) = true) : ∃ n, v = .int n := by
  cases v <;> simp_all [Val.like]
theorem Val.like_arr {v : Val} {lo hi : Int} (h : v.like (.arr lo hi) = true) : ∃ xs, v = .arr xs := by
  cases v <;> simp_all [Val.like]
theorem Val.like_pair {v : Val} {a b : Ty} (h : v.like (.pair a b) = true) :
    ∃ x y, v = .pair x y ∧ x.like a = true ∧ y.like b = true := by
  cases v <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem Val.like_sum {v : Val} {a b : Ty} (h : v.like (.sum a b) = true) :
    (∃ x, v = .inl x ∧ x.like a = true) ∨ ∃ y, v = .inr y ∧ y.like b = true := by
  cases v <;> simp only [Val.like, Bool.false_eq_true] at h
  · exact .inl ⟨_, rfl, h⟩
  · exact .inr ⟨_, rfl, h⟩

theorem Ty.leaves_length : ∀ t : Ty, t.leaves.length = t.width := by
  intro t; induction t <;> simp_all [Ty.leaves, Ty.width]

theorem Ty.zeros_length (t : Ty) : t.zeros.length = t.width := by simp [Ty.zeros, Ty.leaves_length]

theorem Val.width {v : Val} : ∀ {t : Ty}, v.like t = true → (v.leaves t).length = t.width := by
  induction v with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Val.leaves, Ty.width, List.length_append, iha h.1, ihb h.2]
  | inl a ih | inr a ih =>
    intro t h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    simp only [Val.leaves, Ty.width, List.length_cons, List.length_append, ih h, Ty.zeros_length]
  | _ => intro t h; cases t <;> simp_all [Val.like, Val.leaves, Ty.width]

theorem Val.like_like {v : Val} : ∀ {s t : Ty}, v.like s = true → s.like t = true → v.like t = true := by
  induction v with
  | pair a b iha ihb =>
    intro s t h h'
    cases s <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    simp only [Val.like, Bool.and_eq_true]
    exact ⟨iha h.1 h'.1, ihb h.2 h'.2⟩
  | inl a ih | inr a ih =>
    intro s t h h'
    cases s <;> simp only [Val.like, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    first | exact ih h h'.1 | exact ih h h'.2
  | _ => intro s t h h'; cases s <;> cases t <;> simp_all [Val.like, Ty.like]

theorem Ty.like_zeros {s : Ty} : ∀ {t : Ty}, s.like t = true → s.zeros = t.zeros := by
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.zeros] at iha ihb
    simp only [Ty.zeros, Ty.leaves, List.map_cons, List.map_append, iha h.1, ihb h.2, Troth.Ty.default]
  | _ => intro t h; cases t <;> simp_all [Ty.like, Ty.zeros, Ty.leaves, Troth.Ty.default]

theorem Val.leaves_like {v : Val} : ∀ {s t : Ty}, v.like s = true → s.like t = true → v.leaves s = v.leaves t := by
  induction v with
  | pair a b iha ihb =>
    intro s t h h'
    cases s <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    simp only [Val.leaves, iha h.1 h'.1, ihb h.2 h'.2]
  | inl a ih | inr a ih =>
    intro s t h h'
    cases s <;> simp only [Val.like, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    first
    | simp only [Val.leaves, ih h h'.1, Ty.like_zeros h'.2]
    | simp only [Val.leaves, ih h h'.2, Ty.like_zeros h'.1]
  | _ => intros; simp only [Val.leaves]

theorem Ty.like_width {s : Ty} : ∀ {t : Ty}, s.like t = true → s.width = t.width := by
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.width, iha h.1, ihb h.2]
  | _ => intro t h; cases t <;> simp_all [Ty.like, Ty.width]

theorem Ty.default_like : ∀ t : Ty, t.default.like t = true := by
  intro t; induction t <;> simp_all [Ty.default, Val.like]

/-! ## Lists of core expressions -/

/-- Of the same kind, integer or array. -/
def kind : Troth.Val → Troth.Ty → Bool
  | .int _, .int _ _ | .arr _, .arr _ _ => true
  | _, _ => false

def kinds : List Troth.Val → List Troth.Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => kind v t && kinds vs ts
  | _, _ => false

theorem kinds_append : ∀ {vs ws : List Troth.Val} {ts us : List Troth.Ty}, kinds vs ts = true → kinds ws us = true →
    kinds (vs ++ ws) (ts ++ us) = true
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => by
    simp only [kinds, Bool.and_eq_true] at h
    simp only [List.cons_append, kinds, h.1, kinds_append h.2 h', Bool.and_self]
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => by simp [kinds] at h

theorem zeros_kinds (t : Ty) : kinds t.zeros t.leaves = true := by
  unfold Ty.zeros
  induction t.leaves with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [kinds, kind, Troth.Ty.default, ih]

theorem leaves_kinds {v : Val} : ∀ {t : Ty}, v.like t = true → kinds (v.leaves t) t.leaves = true := by
  induction v with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    exact kinds_append (iha h.1) (ihb h.2)
  | inl a ih =>
    intro t h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    simpa [Val.leaves, Ty.leaves, kinds, kind] using kinds_append (ih h) (zeros_kinds _)
  | inr a ih =>
    intro t h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    simpa [Val.leaves, Ty.leaves, kinds, kind] using kinds_append (zeros_kinds _) (ih h)
  | _ => intro t h; cases t <;> simp_all [Val.like, Val.leaves, Ty.leaves, kinds, kind]

/-- What has a value has one of the right kind. -/
def Kinds (σ : Store) : List AExp → List Troth.Ty → Prop
  | [], [] => True
  | e :: es, t :: ts => (∀ v, e.eval σ = .ok v → kind v t = true) ∧ Kinds σ es ts
  | _, _ => False

theorem Kinds.length {σ : Store} : ∀ {es : List AExp} {ts : List Troth.Ty}, Kinds σ es ts → es.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Kinds.length h.2]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Kinds.append {σ : Store} : ∀ {es fs : List AExp} {ts us : List Troth.Ty}, Kinds σ es ts → Kinds σ fs us →
    Kinds σ (es ++ fs) (ts ++ us)
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, h.2.append h'⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

theorem Kinds.take {σ : Store} : ∀ {ts us : List Troth.Ty} {es : List AExp}, Kinds σ es (ts ++ us) →
    Kinds σ (es.take ts.length) ts ∧ Kinds σ (es.drop ts.length) us
  | [], _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _ :: _, h => ⟨⟨h.1, (Kinds.take h.2).1⟩, (Kinds.take h.2).2⟩
  | _ :: _, _, [], h => h.elim

def reads (σ : Store) (xs : List Var) : List Troth.Val := xs.map σ.get

theorem reads_append (σ : Store) (xs ys : List Var) : reads σ (xs ++ ys) = reads σ xs ++ reads σ ys := by
  simp [reads]

theorem evalArgs_vars (σ : Store) : ∀ xs : List Var, evalArgs σ (xs.map .var) = .ok (reads σ xs)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, evalArgs, AExp.eval, evalArgs_vars σ xs, bind, Except.bind]
    rfl

theorem evalArgs_append (σ : Store) : ∀ es fs : List AExp, evalArgs σ (es ++ fs) =
    (evalArgs σ es).bind fun vs => (evalArgs σ fs).bind fun ws => .ok (vs ++ ws)
  | [], fs => by simp only [List.nil_append, evalArgs, Except.bind]; cases evalArgs σ fs <;> rfl
  | e :: es, fs => by
    simp only [List.cons_append, evalArgs, bind, evalArgs_append σ es fs]
    cases e.eval σ with
    | error => rfl
    | ok v =>
      simp only [Except.bind]
      cases evalArgs σ es with
      | error => rfl
      | ok vs => simp only []; cases evalArgs σ fs <;> rfl

theorem evalArgs_cons {σ : Store} {e : AExp} {es : List AExp} {vs : List Troth.Val}
    (h : evalArgs σ (e :: es) = .ok vs) : ∃ v ws, vs = v :: ws ∧ e.eval σ = .ok v ∧ evalArgs σ es = .ok ws := by
  simp only [evalArgs, bind] at h
  cases h1 : e.eval σ with
  | error => simp [h1, Except.bind] at h
  | ok v =>
    cases h2 : evalArgs σ es with
    | error => simp [h1, h2, Except.bind] at h
    | ok ws => simp only [h1, h2, Except.bind, Except.ok.injEq] at h; exact ⟨v, ws, h.symm, rfl, rfl⟩

theorem evalArgs_take {σ : Store} : ∀ {es : List AExp} {vs : List Troth.Val} (n : Nat), evalArgs σ es = .ok vs →
    evalArgs σ (es.take n) = .ok (vs.take n) ∧ evalArgs σ (es.drop n) = .ok (vs.drop n)
  | es, vs, 0, h => ⟨rfl, by simpa using h⟩
  | [], vs, n + 1, h => by
    simp only [evalArgs, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | e :: es, vs, n + 1, h => by
    obtain ⟨v, ws, rfl, h1, h2⟩ := evalArgs_cons h
    obtain ⟨h3, h4⟩ := evalArgs_take n h2
    refine ⟨?_, h4⟩
    simp only [List.take_succ_cons, evalArgs, h1, h3, bind, Except.bind]

theorem evalArgs_simple {σ : Store} : ∀ {es : List AExp}, es.all AExp.simple = true → ∃ vs, evalArgs σ es = .ok vs
  | [], _ => ⟨[], rfl⟩
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨vs, h2⟩ := evalArgs_simple (σ := σ) h.2
    cases e <;> simp only [AExp.simple, Bool.false_eq_true, false_and] at h
    · next n => exact ⟨.int n :: vs, by simp only [evalArgs, AExp.eval, h2, bind, Except.bind]⟩
    · next x => exact ⟨σ.get x :: vs, by simp only [evalArgs, AExp.eval, h2, bind, Except.bind]⟩

/-! ## Source variables in the store -/

/-- The source variables of a body are in the store, and what comes before them, the parameters and results, is as in
`E`, the store on entry. -/
structure Ctx.Rel (C : Ctx) (E : Store) (env : Env) (σ : Store) : Prop where
  len : env.length = C.Γ.length
  var : ∀ x t, C.Γ[x]? = some t → (env.get x).like t = true ∧ reads σ (C.slots x t) = (env.get x).leaves t
  entry : ∀ y : Nat, y < C.base → σ.get y = E.get y

variable {E : Store}

def Code.eval (σ : Store) : Code → Res (List Troth.Val)
  | .vals es => evalArgs σ es
  | .cond b => (b.eval σ).map fun x => [.int (if x then 1 else 0)]

def Code.kinds (σ : Store) (t : Ty) : Code → Prop
  | .vals es => Kinds σ es t.leaves
  | .cond _ => ∃ lo hi, t = .int lo hi

/-- The code `c` has the outcome `o` in `σ`, a value of type `t` or a fault. -/
def Agree (o : Out) (env : Env) (t : Ty) (c : Code) (σ : Store) : Prop :=
  c.kinds σ t ∧ ((∃ v, o = .ok v env ∧ v.like t = true ∧ c.eval σ = .ok (v.leaves t)) ∨
    (∃ f, o = .fault f ∧ c.eval σ = .error f))

theorem kinds_of_reads {σ : Store} : ∀ {xs : List Var} {ts : List Troth.Ty}, kinds (reads σ xs) ts = true →
    Kinds σ (xs.map .var) ts
  | [], [], _ => trivial
  | x :: xs, t :: ts, h => by
    simp only [reads, List.map_cons, kinds, Bool.and_eq_true] at h
    refine ⟨fun v hv => ?_, kinds_of_reads h.2⟩
    simp only [AExp.eval, Except.ok.injEq] at hv
    rw [← hv, h.1]
  | [], _ :: _, h | _ :: _, [], h => by simp [reads, kinds] at h

theorem kinds_vars {σ : Store} {xs : List Var} {v : Val} {t : Ty} (h : v.like t = true) (h' : reads σ xs = v.leaves t) :
    Kinds σ (xs.map .var) t.leaves := kinds_of_reads (h' ▸ leaves_kinds h)

theorem truth_eval {σ : Store} {e : AExp} : (∀ n, e.eval σ = .ok (.int n) → e.truth.eval σ = .ok (n != 0)) ∧
    ∀ f, e.eval σ = .error f → e.truth.eval σ = .error f := by
  have key : ∀ e : AExp, (∀ n, e.eval σ = .ok (.int n) → (BExp.not (.cmp .eq e (.lit 0))).eval σ = .ok (n != 0)) ∧
      ∀ f, e.eval σ = .error f → (BExp.not (.cmp .eq e (.lit 0))).eval σ = .error f := by
    intro e
    constructor
    · intro n h
      simp only [BExp.eval, h, Res.int, bind, Except.bind, AExp.eval, Cmp.eval]
      rfl
    · intro f h
      simp only [BExp.eval, h, Res.int, bind, Except.bind]
  cases e with
  | lit n => exact ⟨fun m h => by simp only [AExp.eval, Except.ok.injEq, Troth.Val.int.injEq] at h; subst h; rfl,
      fun f h => by simp [AExp.eval] at h⟩
  | var x => exact ⟨fun m h => by
      simp only [AExp.eval, Except.ok.injEq] at h
      simp only [AExp.truth, BExp.eval, h, Res.int, bind, Except.bind], fun f h => by simp [AExp.eval] at h⟩
  | _ => exact key _

theorem cond_eval {σ : Store} {c : Code} {b : BExp} {lo hi : Int} (h : c.cond? = some b)
    (hk : c.kinds σ (.int lo hi)) :
    (∀ n, c.eval σ = .ok [.int n] → b.eval σ = .ok (n != 0)) ∧ ∀ f, c.eval σ = .error f → b.eval σ = .error f := by
  cases c with
  | cond b' =>
    simp only [Code.cond?, Option.some.injEq] at h
    subst h
    simp only [Code.eval]
    cases b'.eval σ with
    | error f => simp [Except.map]
    | ok x => cases x <;> simp [Except.map] <;> rintro _ rfl <;> rfl
  | vals es =>
    match es, h with
    | [e], h =>
      simp only [Code.cond?, Option.some.injEq] at h
      subst h
      simp only [Code.eval, evalArgs, bind]
      cases h1 : e.eval σ with
      | error f =>
        simp only [Except.bind, reduceCtorEq, false_implies, implies_true, true_and, Except.error.injEq]
        rintro _ rfl
        exact truth_eval.2 _ h1
      | ok v =>
        simp only [Except.bind, Except.ok.injEq, List.cons.injEq, and_true, reduceCtorEq, false_implies, implies_true]
        rintro n rfl
        exact truth_eval.1 _ h1

theorem cond_run {o : Out} {env : Env} {lo hi : Int} {c : Code} {σ : Store} {b : BExp}
    (h : Agree o env (.int lo hi) c σ) (hb : c.cond? = some b) :
    (∃ n, o = .ok (.int n) env ∧ b.eval σ = .ok (n != 0)) ∨ ∃ f, o = .fault f ∧ b.eval σ = .error f := by
  obtain ⟨hk, h⟩ := h
  obtain ⟨h1, h2⟩ := cond_eval hb hk
  rcases h with ⟨v, rfl, hv, h⟩ | ⟨f, rfl, h⟩
  · obtain ⟨n, rfl⟩ := Val.like_int hv
    exact .inl ⟨n, rfl, h1 n h⟩
  · exact .inr ⟨f, rfl, h2 f h⟩

/-! ## Primitive operations -/

theorem part_eval {σ : Store} : ∀ {t : Ty} {i : Nat} {es fs : List AExp} {v : Val}, part es t i = some fs →
    v.like t = true → evalArgs σ es = .ok (v.leaves t) → Kinds σ es t.leaves →
    ∃ u, t.nth i = some u ∧ (v.nth i).like u = true ∧ evalArgs σ fs = .ok ((v.nth i).leaves u) ∧ Kinds σ fs u.leaves := by
  intro t
  induction t with
  | pair a b _ ihb =>
    intro i es fs v h hv he hk
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    obtain ⟨h1, h2⟩ := evalArgs_take a.width he
    obtain ⟨h3, h4⟩ := Kinds.take hk
    rw [Ty.leaves_length] at h3 h4
    simp only [Val.leaves, ← Val.width hx, List.take_left, List.drop_left] at h1 h2
    rw [Val.width hx] at h1 h2
    cases i with
    | zero => simp only [part, Option.some.injEq] at h; subst h; exact ⟨a, rfl, hx, h1, h3⟩
    | succ i => simp only [part] at h; exact ihb h hy h2 h4
  | _ => intro i es fs v h; simp [part] at h

theorem parts_eval {σ : Store} {t : Ty} {es : List AExp} {v : Val} (hv : v.like t = true)
    (he : evalArgs σ es = .ok (v.leaves t)) (hk : Kinds σ es t.leaves) :
    ∀ {is : List Nat} {xs : List (List AExp)}, is.mapM (part es t) = some xs →
    ∃ us, is.mapM t.nth = some us ∧ (tuple (is.map v.nth)).like (tupleTy us) = true ∧
      evalArgs σ xs.flatten = .ok ((tuple (is.map v.nth)).leaves (tupleTy us)) ∧ Kinds σ xs.flatten (tupleTy us).leaves := by
  intro is
  induction is with
  | nil => intro xs h; simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; exact ⟨[], rfl, rfl, rfl, trivial⟩
  | cons i is ih =>
    intro xs h
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨x, hx, ys, hy, rfl⟩ := h
    obtain ⟨u, h1, h2, h3, h4⟩ := part_eval hx hv he hk
    obtain ⟨us, h5, h6, h7, h8⟩ := ih hy
    refine ⟨u :: us, by simp [List.mapM_cons, h1, h5], ?_, ?_, ?_⟩
    · simp only [List.map_cons, tuple, tupleTy, Val.like, h2, h6, Bool.and_self]
    · simp only [List.flatten_cons, evalArgs_append, h3, h7, Except.bind, List.map_cons, tuple, tupleTy, Val.leaves]
    · exact h4.append h8

/-- The outcome `r` of a primitive operation on a value is the outcome of the code `c`. -/
def PrimAgree (r : Option (Except Fault Val)) (u : Ty) (c : Code) (σ : Store) : Prop :=
  (∃ w, r = some (.ok w) ∧ w.like u = true ∧ c.eval σ = .ok (w.leaves u)) ∨
    (∃ f, r = some (.error f) ∧ c.eval σ = .error f)

theorem eval_one {σ : Store} {e : AExp} {v : Troth.Val} (h : evalArgs σ [e] = .ok [v]) : e.eval σ = .ok v := by
  obtain ⟨_, _, h1, h2, _⟩ := evalArgs_cons h
  simp only [List.cons.injEq] at h1
  rw [h2, h1.1]

theorem eval_two {σ : Store} {a b : AExp} {v w : Troth.Val} (h : evalArgs σ [a, b] = .ok [v, w]) :
    a.eval σ = .ok v ∧ b.eval σ = .ok w := by
  obtain ⟨_, _, h1, h2, h3⟩ := evalArgs_cons h
  simp only [List.cons.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  exact ⟨h2, eval_one h3⟩

theorem Prim.code_ok {σ : Store} {p : Prim} {es : List AExp} {t u : Ty} {c : Code} {v : Val}
    (h : p.code es t = some c) (hu : p.ty t = some u) (hv : v.like t = true)
    (he : evalArgs σ es = .ok (v.leaves t)) (hk : Kinds σ es t.leaves) :
    c.kinds σ u ∧ PrimAgree (p.eval v) u c σ := by
  cases p with
  | bin op lo hi =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    obtain ⟨m, rfl⟩ := Val.like_int hx
    obtain ⟨n, rfl⟩ := Val.like_int hy
    obtain ⟨h1, h2⟩ := eval_two he
    refine ⟨⟨fun v hv => ?_, trivial⟩, ?_⟩
    · simp only [AExp.eval, h1, h2, Res.int, bind, Except.bind] at hv
      split at hv <;> try simp only [reduceCtorEq] at hv
      split at hv <;> try simp only [reduceCtorEq] at hv
      split at hv <;> simp only [reduceCtorEq, Except.ok.injEq] at hv
      subst hv
      rfl
    · simp only [PrimAgree, Prim.eval, fit, Code.eval, evalArgs, AExp.eval, h1, h2, Res.int, bind, Except.bind]
      split
      · exact .inr ⟨_, rfl, rfl⟩
      · split
        · exact .inr ⟨_, rfl, rfl⟩
        · split
          · exact .inl ⟨_, rfl, rfl, rfl⟩
          · exact .inr ⟨_, rfl, rfl⟩
  | cast lo hi =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨n, rfl⟩ := Val.like_int hv
    have h1 := eval_one he
    refine ⟨⟨fun v hv => ?_, trivial⟩, ?_⟩
    · simp only [AExp.eval, h1, Res.int, bind, Except.bind] at hv
      split at hv <;> simp only [reduceCtorEq, Except.ok.injEq] at hv
      subst hv
      rfl
    · simp only [PrimAgree, Prim.eval, fit, Code.eval, evalArgs, AExp.eval, h1, Res.int, bind, Except.bind]
      split
      · exact .inl ⟨_, rfl, rfl, rfl⟩
      · exact .inr ⟨_, rfl, rfl⟩
  | cmp op =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    obtain ⟨m, rfl⟩ := Val.like_int hx
    obtain ⟨n, rfl⟩ := Val.like_int hy
    obtain ⟨h1, h2⟩ := eval_two he
    refine ⟨⟨_, _, rfl⟩, .inl ⟨_, rfl, rfl, ?_⟩⟩
    simp only [Code.eval, BExp.eval, h1, h2, Res.int, bind, Except.bind, Except.map]
    rfl
  | not =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨n, rfl⟩ := Val.like_int hv
    refine ⟨⟨_, _, rfl⟩, .inl ⟨_, rfl, rfl, ?_⟩⟩
    simp only [Code.eval, BExp.eval, truth_eval.1 _ (eval_one he), bind, Except.bind, Except.map, bne, Bool.not_not]
    rfl
  | len =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨xs, rfl⟩ := Val.like_arr hv
    have h1 := eval_one he
    refine ⟨⟨fun v hv => ?_, trivial⟩, .inl ⟨_, rfl, rfl, ?_⟩⟩
    · simp only [AExp.eval, h1, Res.arr, bind, Except.bind, Except.ok.injEq] at hv
      subst hv
      rfl
    · simp only [Code.eval, evalArgs, AExp.eval, h1, Res.arr, bind, Except.bind, Val.leaves]
  | idx =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    obtain ⟨xs, rfl⟩ := Val.like_arr hx
    obtain ⟨n, rfl⟩ := Val.like_int hy
    obtain ⟨h1, h2⟩ := eval_two he
    refine ⟨⟨fun v hv => ?_, trivial⟩, ?_⟩
    · simp only [AExp.eval, h1, h2, Res.arr, Res.int, bind, Except.bind] at hv
      split at hv <;> simp only [reduceCtorEq, Except.ok.injEq] at hv
      subst hv
      rfl
    · simp only [PrimAgree, Prim.eval, Code.eval, evalArgs, AExp.eval, h1, h2, Res.arr, Res.int, bind, Except.bind]
      split
      · exact .inl ⟨_, rfl, rfl, rfl⟩
      · exact .inr ⟨_, rfl, rfl⟩
  | pick is =>
    simp only [Prim.code, Option.map_eq_map, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨_, xs, h, rfl⟩ := h
    simp only [Prim.ty, Option.map_eq_map, Option.map_eq_some_iff] at hu
    obtain ⟨us, h', rfl⟩ := hu
    obtain ⟨us', h1, h2, h3, h4⟩ := parts_eval hv he hk h
    rw [h'] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact ⟨h4, .inl ⟨_, rfl, h2, h3⟩⟩
  | fill | collect => simp [Prim.code] at h

/-- A fault of the operand is the fault of the whole. -/
theorem Prim.code_error {σ : Store} {p : Prim} {es : List AExp} {t u : Ty} {c : Code} {f : Fault}
    (h : p.code es t = some c) (hu : p.ty t = some u) (he : evalArgs σ es = .error f) (hk : Kinds σ es t.leaves) :
    c.kinds σ u ∧ c.eval σ = .error f := by
  have two : ∀ {a b : AExp}, evalArgs σ [a, b] = .error f →
      a.eval σ = .error f ∨ ∃ v, a.eval σ = .ok v ∧ b.eval σ = .error f := by
    intro a b h
    simp only [evalArgs, bind] at h
    cases h1 : a.eval σ with
    | error g => simp only [h1, Except.bind, Except.error.injEq] at h; exact .inl (by rw [h])
    | ok v =>
      cases h2 : b.eval σ with
      | error g => simp only [h1, h2, Except.bind, Except.error.injEq] at h; exact .inr ⟨v, rfl, by rw [h]⟩
      | ok w => simp [h1, h2, Except.bind] at h
  have one : ∀ {a : AExp}, evalArgs σ [a] = .error f → a.eval σ = .error f := by
    intro a h
    simp only [evalArgs, bind] at h
    cases h1 : a.eval σ with
    | error g => simp only [h1, Except.bind, Except.error.injEq] at h; rw [h]
    | ok v => simp [h1, Except.bind] at h
  cases p with
  | bin op lo hi =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    rcases two he with h1 | ⟨v, h1, h2⟩
    · simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, h1, Res.int, bind, Except.bind]
    · have h3 := hk.1 v h1
      cases v <;> simp only [kind, Bool.false_eq_true] at h3
      simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, h1, h2, Res.int, bind, Except.bind]
  | cmp op =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    rcases two he with h1 | ⟨v, h1, h2⟩
    · simp [Code.kinds, Code.eval, BExp.eval, h1, Res.int, bind, Except.bind, Except.map]
    · have h3 := hk.1 v h1
      cases v <;> simp only [kind, Bool.false_eq_true] at h3
      simp [Code.kinds, Code.eval, BExp.eval, h1, h2, Res.int, bind, Except.bind, Except.map]
  | idx =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    rcases two he with h1 | ⟨v, h1, h2⟩
    · simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, h1, Res.arr, bind, Except.bind]
    · have h3 := hk.1 v h1
      cases v <;> simp only [kind, Bool.false_eq_true] at h3
      simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, h1, h2, Res.arr, Res.int, bind, Except.bind]
  | cast lo hi | len =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, one he, Res.int, Res.arr, bind, Except.bind]
  | not =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    simp [Code.kinds, Code.eval, BExp.eval, truth_eval.2 _ (one he), bind, Except.bind, Except.map]
  | pick is =>
    simp only [Prim.code, Option.ite_none_right_eq_some] at h
    obtain ⟨vs, hs⟩ := evalArgs_simple (σ := σ) h.1
    rw [hs] at he
    simp at he
  | fill | collect => simp [Prim.code] at h

/-! ## Expressions -/

theorem Val.truth?_int (n : Int) : (Val.int n).truth? = some (n != 0) := rfl

theorem Exp.code_run {C : Ctx} {env : Env} {σ : Store} (R : C.Rel E env σ) (call : Nat → List Val → End)
    (holds : Spec → Env → Bool) (n : Nat) :
    ∀ (e : Exp) {c : Code} {t : Ty}, e.code C = some c → e.ty C = some t → Agree (e.run call holds n env) env t c σ := by
  intro e
  induction e with
  | unit =>
    intro c t h ht
    simp only [Exp.code, Exp.ty, Option.some.injEq] at h ht
    subst h ht
    exact ⟨trivial, .inl ⟨.unit, rfl, rfl, rfl⟩⟩
  | lit k =>
    intro c t h ht
    simp only [Exp.code, Exp.ty, Option.some.injEq] at h ht
    subst h ht
    refine ⟨⟨fun v hv => ?_, trivial⟩, .inl ⟨.int k, rfl, rfl, rfl⟩⟩
    simp only [AExp.eval, Except.ok.injEq] at hv
    subst hv
    rfl
  | var x =>
    intro c t h ht
    simp only [Exp.ty] at ht
    simp only [Exp.code, ht, bind, Option.bind_some, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := R.var x t ht
    exact ⟨kinds_vars h1 h2, .inl ⟨_, rfl, h1, by rw [Code.eval, evalArgs_vars, h2]⟩⟩
  | pair a b iha ihb =>
    intro c t h ht
    simp only [Exp.ty, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    simp only [Exp.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next es fs ha hb =>
    subst h
    obtain ⟨ka, iha⟩ := iha ha hta
    obtain ⟨kb, ihb⟩ := ihb hb htb
    refine ⟨ka.append kb, ?_⟩
    simp only [Code.eval] at iha ihb
    simp only [Exp.run, Code.eval, evalArgs_append]
    rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · rcases ihb with ⟨w, h4, h5, h6⟩ | ⟨f, h4, h6⟩
      · exact .inl ⟨.pair v w, by simp [h1, h4, Out.andThen], by simp [Val.like, h2, h5], by
          simp [h3, h6, Except.bind, Val.leaves]⟩
      · exact .inr ⟨f, by simp [h1, h4, Out.andThen], by simp [h3, h6, Except.bind]⟩
    · exact .inr ⟨f, by simp [h1, Out.andThen], by simp [h3, Except.bind]⟩
  | fst a iha =>
    intro c t h ht
    simp only [Exp.code] at h
    split at h <;> try simp only [reduceCtorEq] at h
    next es s u ha hta =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hs, rfl⟩ := h
    simp only [Exp.ty, hta, Option.some.injEq] at ht
    subst ht
    obtain ⟨ka, iha⟩ := iha ha hta
    have hk := (Kinds.take ka).1
    rw [Ty.leaves_length] at hk
    refine ⟨hk, .inl ?_⟩
    rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h2
      refine ⟨x, by simp [Exp.run, h1, Out.andThen, Val.fst], hx, ?_⟩
      show evalArgs σ (es.take s.width) = _
      rw [← Val.width hx, (evalArgs_take _ h3).1, Val.leaves, List.take_left]
    · obtain ⟨vs, h4⟩ := evalArgs_simple (σ := σ) hs
      simp only [Code.eval, h4, reduceCtorEq] at h3
  | snd a iha =>
    intro c t h ht
    simp only [Exp.code] at h
    split at h <;> try simp only [reduceCtorEq] at h
    next es s u ha hta =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hs, rfl⟩ := h
    simp only [Exp.ty, hta, Option.some.injEq] at ht
    subst ht
    obtain ⟨ka, iha⟩ := iha ha hta
    have hk := (Kinds.take ka).2
    rw [Ty.leaves_length] at hk
    refine ⟨hk, .inl ?_⟩
    rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h2
      refine ⟨y, by simp [Exp.run, h1, Out.andThen, Val.snd], hy, ?_⟩
      show evalArgs σ (es.drop s.width) = _
      rw [← Val.width hx, (evalArgs_take _ h3).2, Val.leaves, List.drop_left]
    · obtain ⟨vs, h4⟩ := evalArgs_simple (σ := σ) hs
      simp only [Code.eval, h4, reduceCtorEq] at h3
  | prim p a iha =>
    intro c t h ht
    simp only [Exp.ty, bind, Option.bind_eq_some_iff] at ht
    obtain ⟨ta, hta, ht⟩ := ht
    simp only [Exp.code] at h
    split at h
    · next b ha =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Prim.ty, Option.some.injEq] at ht
      subst ht
      obtain ⟨⟨lo, hi, rfl⟩, iha⟩ := iha ha hta
      refine ⟨⟨_, _, rfl⟩, ?_⟩
      simp only [Code.eval] at iha ⊢
      rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
      · obtain ⟨k, rfl⟩ := Val.like_int h2
        refine .inl ⟨ofBool (k == 0), by simp [Exp.run, h1, Out.andThen, Prim.eval], rfl, ?_⟩
        cases hb : b.eval σ with
        | error => simp [hb, Except.map] at h3
        | ok x =>
          simp only [hb, Except.map, Except.ok.injEq, Val.leaves, List.cons.injEq, and_true, Troth.Val.int.injEq] at h3
          subst h3
          cases x <;> simp [BExp.eval, hb, bind, Except.bind, Except.map] <;> rfl
      · refine .inr ⟨f, by simp [Exp.run, h1, Out.andThen], ?_⟩
        cases hb : b.eval σ with
        | error => simp [hb, Except.map] at h3; subst h3; simp [BExp.eval, hb, bind, Except.bind, Except.map]
        | ok x => simp [hb, Except.map] at h3
    · next _ es ta' ha hta' =>
      rw [hta] at hta'
      simp only [Option.some.injEq] at hta'
      subst hta'
      obtain ⟨ka, iha⟩ := iha ha hta
      rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
      · obtain ⟨h4, h5⟩ := Prim.code_ok h ht h2 h3 ka
        refine ⟨h4, ?_⟩
        rcases h5 with ⟨w, h5, h6, h7⟩ | ⟨f, h5, h6⟩
        · exact .inl ⟨w, by simp [Exp.run, h1, Out.andThen, h5], h6, h7⟩
        · exact .inr ⟨f, by simp [Exp.run, h1, Out.andThen, h5], h6⟩
      · obtain ⟨h4, h5⟩ := Prim.code_error h ht h3 ka
        exact ⟨h4, .inr ⟨f, by simp [Exp.run, h1, Out.andThen], h5⟩⟩
    · simp at h
  | and a b iha ihb =>
    intro c t h ht
    simp only [Exp.ty] at ht
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    next hta htb =>
    subst ht
    simp only [Exp.code, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ca, ha, x, hx, cb, hb, y, hy, rfl⟩ := h
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    simp only [Exp.run, Code.eval, BExp.eval, bind]
    rcases cond_run (iha ha hta) hx with ⟨m, h1, h2⟩ | ⟨f, h1, h2⟩
    · rcases cond_run (ihb hb htb) hy with ⟨k, h3, h4⟩ | ⟨f, h3, h4⟩
      · refine .inl ⟨ofBool ((m != 0) && (k != 0)), ?_, rfl, ?_⟩
        · simp only [h1, h3, Out.test, Out.andThen, Val.truth?_int]
          cases m != 0 <;> rfl
        · simp only [h2, h4, Except.bind, Val.leaves, ofBool]
          cases m != 0 <;> rfl
      · simp only [h1, h2, h3, h4, Out.test, Out.andThen, Val.truth?_int, Except.bind]
        cases m != 0
        · exact .inl ⟨_, rfl, rfl, rfl⟩
        · exact .inr ⟨f, rfl, rfl⟩
    · exact .inr ⟨f, by simp only [h1, Out.test, Out.andThen], by simp only [h2, Except.bind, Except.map]⟩
  | or a b iha ihb =>
    intro c t h ht
    simp only [Exp.ty] at ht
    split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht
    next hta htb =>
    subst ht
    simp only [Exp.code, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ca, ha, x, hx, cb, hb, y, hy, rfl⟩ := h
    refine ⟨⟨_, _, rfl⟩, ?_⟩
    simp only [Exp.run, Code.eval, BExp.eval, bind]
    rcases cond_run (iha ha hta) hx with ⟨m, h1, h2⟩ | ⟨f, h1, h2⟩
    · rcases cond_run (ihb hb htb) hy with ⟨k, h3, h4⟩ | ⟨f, h3, h4⟩
      · refine .inl ⟨ofBool ((m != 0) || (k != 0)), ?_, rfl, ?_⟩
        · simp only [h1, h3, Out.test, Out.andThen, Val.truth?_int]
          cases m != 0 <;> rfl
        · simp only [h2, h4, Except.bind, Val.leaves, ofBool]
          cases m != 0 <;> rfl
      · simp only [h1, h2, h3, h4, Out.test, Out.andThen, Val.truth?_int, Except.bind]
        cases m != 0
        · exact .inr ⟨f, rfl, rfl⟩
        · exact .inl ⟨_, rfl, rfl, rfl⟩
    · exact .inr ⟨f, by simp only [h1, Out.test, Out.andThen], by simp only [h2, Except.bind, Except.map]⟩
  | «at» l a iha => intro c t h ht; exact iha h ht
  | _ => intro c t h; simp [Exp.code] at h

/-! ## Assignments -/

/-- The stores hold the same values. -/
def Same (σ σ' : Store) : Prop := ∀ x, σ.get x = σ'.get x

theorem Same.set {σ σ' : Store} (h : Same σ σ') (x : Var) (v : Troth.Val) : Same (σ.set x v) (σ'.set x v) := by
  intro y; rw [Store.get_set, Store.get_set, h y]

theorem Same.setMany : ∀ {xs : List Var} {vs : List Troth.Val} {σ σ' : Store}, Same σ σ' →
    Same (σ.setMany xs vs) (σ'.setMany xs vs)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | x :: _, v :: _, _, _, h => (h.set x v).setMany

theorem Same.reads {σ σ' : Store} (h : Same σ σ') (xs : List Var) : reads σ xs = reads σ' xs :=
  List.map_congr_left fun x _ => h x

theorem Ctx.Rel.same {C : Ctx} {env : Env} {σ σ' : Store} (R : C.Rel E env σ) (h : Same σ σ') : C.Rel E env σ' :=
  ⟨R.len, fun x t hx => ⟨(R.var x t hx).1, by rw [← h.reads]; exact (R.var x t hx).2⟩,
    fun y hy => by rw [← h y, R.entry y hy]⟩

theorem setMany_append : ∀ {xs ys : List Var} {vs ws : List Troth.Val} {σ : Store}, xs.length = vs.length →
    σ.setMany (xs ++ ys) (vs ++ ws) = (σ.setMany xs vs).setMany ys ws
  | [], _, [], _, _, _ => rfl
  | _ :: xs, _, _ :: vs, _, _, h => by
    simp only [List.cons_append, Store.setMany]
    exact setMany_append (by simpa using h)

theorem reads_setMany_of_not_mem {xs ys : List Var} {vs : List Troth.Val} {σ : Store} (h : ∀ y ∈ ys, y ∉ xs) :
    reads (σ.setMany xs vs) ys = reads σ ys :=
  List.map_congr_left fun y hy => Store.get_setMany_of_not_mem (h y hy)

theorem reads_setMany : ∀ {xs : List Var} {vs : List Troth.Val} {σ : Store}, distinct xs = true →
    xs.length = vs.length → reads (σ.setMany xs vs) xs = vs
  | [], [], _, _, _ => rfl
  | x :: xs, v :: vs, σ, h, hl => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    have ih := reads_setMany (σ := σ.set x v) h.2 (by simpa using hl)
    simp only [reads] at ih
    simp only [reads, List.map_cons, Store.setMany, ih, Store.get_setMany_of_not_mem h.1, Store.get_set, ite_true]

/-- Writing what is there already. -/
theorem setMany_reads : ∀ {xs : List Var} {σ : Store}, Same (σ.setMany xs (reads σ xs)) σ
  | [], _ => fun _ => rfl
  | x :: xs, σ => by
    have h : Same (σ.set x (σ.get x)) σ := by
      intro y; rw [Store.get_set]; split
      · next h => rw [h]
      · rfl
    intro y
    simp only [reads, List.map_cons, Store.setMany]
    rw [Same.setMany h y]
    exact setMany_reads y

theorem distinct_disjoint : ∀ {xs ys : List Var}, distinct (xs ++ ys) = true → ∀ y ∈ ys, y ∉ xs
  | [], _, _, _, _ => List.not_mem_nil
  | x :: xs, ys, h, y, hy => by
    simp only [List.cons_append, distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_append, not_or] at h
    simp only [List.mem_cons, not_or]
    exact ⟨fun e => h.1.2 (e ▸ hy), distinct_disjoint h.2 y hy⟩

theorem distinct_take {xs : List Var} (n : Nat) (h : distinct xs = true) :
    distinct (xs.take n) = true ∧ distinct (xs.drop n) = true ∧ ∀ y ∈ xs.drop n, y ∉ xs.take n := by
  have h' : distinct (xs.take n ++ xs.drop n) = true := by rwa [List.take_append_drop]
  exact ⟨(distinct_append h').1, (distinct_append h').2, distinct_disjoint h'⟩

theorem mem_slots {C : Ctx} {x : Nat} {t : Ty} {y : Nat} : y ∈ C.slots x t ↔
    C.base + widths (C.Γ.take x) ≤ y ∧ y < C.base + widths (C.Γ.take x) + t.width := by
  simp only [Ctx.slots, List.mem_range'_1]

theorem widths_take {Γ : List Ty} : ∀ {x y : Nat} {t : Ty}, Γ[x]? = some t → x < y →
    widths (Γ.take x) + t.width ≤ widths (Γ.take y) := by
  induction Γ with
  | nil => intro x y t h; simp at h
  | cons s Γ ih =>
    intro x y t h hxy
    obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [widths, List.take_succ_cons]
    | succ x =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h (show x < y by omega)
      simp only [widths, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem slots_disjoint {C : Ctx} {x y : Nat} {s t : Ty} (hx : C.Γ[x]? = some s) (hy : C.Γ[y]? = some t) (h : x ≠ y) :
    ∀ z ∈ C.slots x s, z ∉ C.slots y t := by
  intro (z : Nat) h1 h2
  rw [mem_slots] at h1 h2
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := widths_take hx h; omega
  · have := widths_take hy h; omega

/-- Below the first variable that belongs to no source variable. -/
theorem slots_lt {C : Ctx} {x : Nat} {t : Ty} (hx : C.Γ[x]? = some t) :
    ∀ y : Nat, y ∈ C.slots x t → C.base ≤ y ∧ y < C.base + widths C.Γ := by
  intro y hy
  rw [mem_slots] at hy
  have := widths_take hx (y := C.Γ.length) (by
    rcases Nat.lt_or_ge x C.Γ.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hx)
  rw [List.take_length] at this
  omega

theorem distinct_range' : ∀ (n a : Nat), distinct (List.range' a n) = true
  | 0, _ => rfl
  | n + 1, a => by
    simp only [List.range'_succ, distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_range'_1, distinct_range' n, and_true]
    omega

theorem Env.get_set {env : Env} {x y : Nat} {v : Val} (h : x < env.length) :
    Env.get (env.set x v) y = if x = y then v else env.get y := by
  simp only [Env.get, List.getD_eq_getElem?_getD, List.getElem?_set]
  split
  · next h' => subst h'; simp
  · rfl

/-- The slots of a place hold its value. -/
theorem Place.slots_read {C : Ctx} {env : Env} {σ : Store} (R : C.Rel E env σ) : ∀ {p : Place} {xs : List Var} {t : Ty},
    p.slots C = some (xs, t) → (p.read env).like t = true ∧ reads σ xs = (p.read env).leaves t ∧
      ∀ x : Nat, x ∈ xs → C.base ≤ x ∧ x < C.base + widths C.Γ := by
  intro p
  induction p with
  | unit =>
    intro xs t h
    simp only [Place.slots, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, by simp⟩
  | var x =>
    intro xs t h
    simp only [Place.slots, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨t', h, rfl, rfl⟩ := h
    exact ⟨(R.var x _ h).1, (R.var x _ h).2, slots_lt h⟩
  | fst p ih =>
    intro xs t h
    simp only [Place.slots] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    next ys a b hp =>
    obtain ⟨_, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih hp
    obtain ⟨v, w, hv, h4, h5⟩ := Val.like_pair h1
    rw [hv, Val.leaves] at h2
    refine ⟨by simp only [Place.read, hv]; exact h4, ?_, fun x hx => h3 x (List.mem_of_mem_take hx)⟩
    simp only [Place.read, hv, Val.fst, reads, List.map_take] at h2 ⊢
    rw [h2, ← Val.width h4, List.take_left]
  | snd p ih =>
    intro xs t h
    simp only [Place.slots] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    next ys a b hp =>
    obtain ⟨_, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ih hp
    obtain ⟨v, w, hv, h4, h5⟩ := Val.like_pair h1
    rw [hv, Val.leaves] at h2
    refine ⟨by simp only [Place.read, hv]; exact h5, ?_, fun x hx => h3 x (List.mem_of_mem_drop hx)⟩
    simp only [Place.read, hv, Val.snd, reads, List.map_drop] at h2 ⊢
    rw [h2, ← Val.width h4, List.drop_left]
  | pair p q ihp ihq =>
    intro xs t h
    simp only [Place.slots, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ys, a⟩, hp, ⟨zs, b⟩, hq, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := ihp hp
    obtain ⟨h4, h5, h6⟩ := ihq hq
    refine ⟨by simp [Place.read, Val.like, h1, h4], ?_, ?_⟩
    · simp only [reads] at h2 h5
      simp only [Place.read, Val.leaves, reads, List.map_append, h2, h5]
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h3 x hx
      · exact h6 x hx
  | elem p i => intro xs t h; simp [Place.slots] at h

/-- Writing to a place is writing to its slots. -/
theorem Place.slots_write {C : Ctx} : ∀ {p : Place} {xs : List Var} {t : Ty} {env : Env} {σ : Store} {v : Val},
    C.Rel E env σ → p.slots C = some (xs, t) → v.like t = true → C.Rel E (p.write env v) (σ.setMany xs (v.leaves t)) := by
  intro p
  induction p with
  | unit =>
    intro xs t env σ v R h hv
    simp only [Place.slots, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact R
  | var x =>
    intro xs t env σ v R h hv
    simp only [Place.slots, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨t', h, rfl, rfl⟩ := h
    have hx : x < env.length := by
      rw [R.len]
      rcases Nat.lt_or_ge x C.Γ.length with h' | h'
      · exact h'
      · simp [List.getElem?_eq_none h'] at h
    refine ⟨by simp [Place.write, R.len], fun y s hy => ?_, fun y hy => ?_⟩
    case refine_2 =>
      rw [Store.get_setMany_of_not_mem fun h' => Nat.not_lt.mpr (slots_lt h y h').1 hy, R.entry y hy]
    simp only [Place.write, Env.get_set hx]
    split
    · next hxy =>
      subst hxy
      rw [h] at hy
      simp only [Option.some.injEq] at hy
      subst hy
      exact ⟨hv, reads_setMany (distinct_range' _ _) (by rw [Val.width hv, Ctx.slots, List.length_range'])⟩
    · next hxy =>
      rw [reads_setMany_of_not_mem (slots_disjoint hy h (Ne.symm hxy))]
      exact R.var y s hy
  | fst p ih =>
    intro xs t env σ v R h hv
    have hr := fun xs t => Place.slots_read R (p := p) (xs := xs) (t := t)
    simp only [Place.slots] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    next ys a b hp =>
    obtain ⟨hd, rfl, rfl⟩ := h
    obtain ⟨h1, h2, _⟩ := hr _ _ hp
    obtain ⟨x, y, he, h4, h5⟩ := Val.like_pair h1
    have hl : (ys.take a.width).length = (v.leaves a).length := by
      have := congrArg List.length h2
      simp only [reads, List.length_map, he, Val.leaves, List.length_append, Val.width h4] at this
      rw [List.length_take, this, Val.width hv]
      omega
    have := ih (v := .pair v y) R hp (by simp [Val.like, hv, h5])
    simp only [Place.write, he, Val.snd]
    refine this.same ?_
    simp only [Val.leaves]
    rw [← List.take_append_drop a.width ys, setMany_append hl, List.take_append_drop]
    have h6 : reads (σ.setMany (ys.take a.width) (v.leaves a)) (ys.drop a.width) = y.leaves b := by
      rw [reads_setMany_of_not_mem (distinct_take _ hd).2.2]
      simp only [he, Val.leaves, reads] at h2
      rw [reads, List.map_drop, h2, ← Val.width h4, List.drop_left]
    rw [← h6]
    exact setMany_reads
  | snd p ih =>
    intro xs t env σ v R h hv
    have hr := fun xs t => Place.slots_read R (p := p) (xs := xs) (t := t)
    simp only [Place.slots] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    next ys a b hp =>
    obtain ⟨hd, rfl, rfl⟩ := h
    obtain ⟨h1, h2, _⟩ := hr _ _ hp
    obtain ⟨x, y, he, h4, h5⟩ := Val.like_pair h1
    have hl : (ys.take a.width).length = (x.leaves a).length := by
      have := congrArg List.length h2
      simp only [reads, List.length_map, he, Val.leaves, List.length_append, Val.width h4] at this
      rw [List.length_take, this, Val.width h4]
      omega
    have := ih (v := .pair x v) R hp (by simp [Val.like, hv, h4])
    simp only [Place.write, he, Val.fst]
    refine this.same ?_
    simp only [Val.leaves]
    rw [← List.take_append_drop a.width ys, setMany_append hl, List.take_append_drop]
    have h6 : reads σ (ys.take a.width) = x.leaves a := by
      simp only [he, Val.leaves, reads] at h2
      rw [reads, List.map_take, h2, ← Val.width h4, List.take_left]
    rw [← h6]
    exact Same.setMany setMany_reads
  | pair p q ihp ihq =>
    intro xs t env σ v R h hv
    simp only [Place.slots, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ys, a⟩, hp, ⟨zs, b⟩, hq, rfl, rfl⟩ := h
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    have hl : ys.length = (x.leaves a).length := by
      have h1 := Place.slots_read R hp
      have := congrArg List.length h1.2.1
      simp only [reads, List.length_map] at this
      rw [this, Val.width h1.1, Val.width hx]
    simp only [Place.write, Val.fst, Val.snd, Val.leaves, setMany_append hl]
    exact ihq (ihp R hp hx) hq hy
  | elem p i => intro xs t env σ v R h; simp [Place.slots] at h

end Troth.Src
