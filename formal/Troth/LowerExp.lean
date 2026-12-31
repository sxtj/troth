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
  | .rows xs, .rows t => (cols t xs).map .arr
  | _, _ => []

/-- Has the type, except for ranges. Without a column, an array of structs has to be empty. -/
def Val.like : Val → Ty → Bool
  | .unit, .unit | .int _, .int _ _ | .arr _, .arr _ _ => true
  | .pair v w, .pair a b => v.like a && w.like b
  | .inl v, .sum a _ => v.like a
  | .inr v, .sum _ b => v.like b
  | .rows xs, .rows t => (t.width != 0 || xs.isEmpty) && xs.all (·.like t)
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

theorem Val.like_rows {v : Val} {t : Ty} (h : v.like (.rows t) = true) :
    ∃ xs, v = .rows xs ∧ (t.width ≠ 0 ∨ xs = []) ∧ ∀ x ∈ xs, x.like t = true := by
  cases v <;> simp only [Val.like, Bool.false_eq_true, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff,
    List.all_eq_true] at h
  exact ⟨_, rfl, h⟩

theorem Val.rows_like {xs : List Elem} {t : Ty} (hw : t.width ≠ 0 ∨ xs = []) (h : ∀ x ∈ xs, x.like t = true) :
    (Val.rows xs).like (.rows t) = true := by
  simp only [Val.like, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.isEmpty_iff, List.all_eq_true]
  exact ⟨hw, h⟩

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
  | rows xs =>
    intro t h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    simp only [Val.leaves, List.length_map, cols_count, Ty.width]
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
  | rows xs =>
    intro s t h h'
    cases s with
    | rows s =>
      cases t <;> simp only [Ty.like, Bool.false_eq_true] at h'
      obtain ⟨_, he, h1, h2⟩ := Val.like_rows h
      cases he
      exact Val.rows_like (Ty.like_width h' ▸ h1) fun x hx => Elem.like_like (h2 x hx) h'
    | _ => simp [Val.like] at h
  | _ => intro s t h h'; cases s <;> cases t <;> simp_all [Val.like, Ty.like]

theorem zeros_rows (t : Ty) : (Ty.rows t).zeros = List.replicate t.width (.arr []) := by
  rw [← Ty.leaves_length t, Ty.zeros, Ty.leaves, List.map_map, ← List.map_const']
  exact List.map_congr_left fun t _ => by cases t <;> rfl

theorem Ty.like_zeros {s : Ty} : ∀ {t : Ty}, s.like t = true → s.zeros = t.zeros := by
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.zeros] at iha ihb
    simp only [Ty.zeros, Ty.leaves, List.map_cons, List.map_append, iha h.1, ihb h.2, Troth.Ty.default]
  | rows a =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.false_eq_true] at h
    rw [zeros_rows, zeros_rows, Ty.like_width h]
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
  | rows xs =>
    intro s t h h'
    cases s <;> simp only [Val.like, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.false_eq_true] at h'
    simp only [Val.leaves, cols_like h']
  | _ => intros; simp only [Val.leaves]

theorem Ty.default_like : ∀ t : Ty, t.default.like t = true := by
  intro t; induction t <;> simp_all [Ty.default, Val.like]

/-- The side of a sum that isn't there has the same integers in an element and outside of arrays. -/
theorem ints_unit : ∀ {t : Ty}, t.flat = true → (Elem.unit.ints t).map .int = t.zeros := by
  intro t
  induction t with
  | pair a b iha ihb | sum a b iha ihb =>
    intro h
    simp only [Ty.flat, Bool.and_eq_true] at h
    simp only [Ty.zeros] at iha ihb
    simp only [Elem.ints, Elem.fst, Elem.snd, Elem.toInt, List.map_cons, List.map_append, iha h.1, ihb h.2, Ty.zeros, Ty.leaves,
      Troth.Ty.default]
  | _ => intro h; simp_all [Ty.flat, Elem.ints, Elem.toInt, Ty.zeros, Ty.leaves, Troth.Ty.default]

theorem Elem.val_like {x : Elem} : ∀ {t : Ty}, x.like t = true → t.flat = true →
    x.val.like t = true ∧ x.val.leaves t = (x.ints t).map .int := by
  induction x with
  | pair a b iha ihb =>
    intro t h hf
    cases t <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at hf
    simp only [Elem.val, Val.like, Val.leaves, iha h.1 hf.1, ihb h.2 hf.2, Elem.ints, Elem.fst, Elem.snd, List.map_append,
      Bool.and_self, and_self]
  | inl a ih | inr a ih =>
    intro t h hf
    cases t <;> simp only [Elem.like, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at hf
    first
    | simp only [Elem.val, Val.like, Val.leaves, ih h hf.1, Elem.ints, Elem.fst, Elem.snd, Elem.toInt, List.map_cons,
        List.map_append, ints_unit hf.2, and_self]
    | simp only [Elem.val, Val.like, Val.leaves, ih h hf.2, Elem.ints, Elem.fst, Elem.snd, Elem.toInt, List.map_cons,
        List.map_append, ints_unit hf.1, and_self]
  | _ => intro t h _; cases t <;> simp_all [Elem.like, Elem.val, Val.like, Val.leaves, Elem.ints, Elem.toInt]

theorem Val.elem_like {v : Val} : ∀ {t : Ty}, v.like t = true → t.flat = true →
    v.elem.like t = true ∧ v.leaves t = (v.elem.ints t).map .int := by
  induction v with
  | pair a b iha ihb =>
    intro t h hf
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at hf
    simp only [Val.elem, Elem.like, Val.leaves, iha h.1 hf.1, ihb h.2 hf.2, Elem.ints, Elem.fst, Elem.snd, List.map_append,
      Bool.and_self, and_self]
  | inl a ih | inr a ih =>
    intro t h hf
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    simp only [Ty.flat, Bool.and_eq_true] at hf
    first
    | simp only [Val.elem, Elem.like, Val.leaves, ih h hf.1, Elem.ints, Elem.fst, Elem.snd, Elem.toInt, List.map_cons,
        List.map_append, ints_unit hf.2, and_self]
    | simp only [Val.elem, Elem.like, Val.leaves, ih h hf.2, Elem.ints, Elem.fst, Elem.snd, Elem.toInt, List.map_cons,
        List.map_append, ints_unit hf.1, and_self]
  | _ => intro t h hf; cases t <;> simp_all [Val.like, Ty.flat, Val.elem, Elem.like, Val.leaves, Elem.ints, Elem.toInt]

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
  | rows xs =>
    intro t h
    cases t with
    | rows t =>
      have : ∀ {cs : List (List Int)} {ts : List Troth.Ty}, cs.length = ts.length →
          kinds (cs.map .arr) (ts.map column) = true := by
        intro cs
        induction cs with
        | nil => intro ts h; cases ts <;> simp_all [kinds]
        | cons c cs ih => intro ts h; cases ts with
          | nil => simp at h
          | cons t ts => cases t <;> simpa [kinds, kind, column] using ih (by simpa using h)
      exact this (by rw [cols_count, Ty.leaves_length])
    | _ => simp [Val.like] at h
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

/-- Each part of the code has this fault. So a part of it has it too. -/
def Code.Fails (σ : Store) (f : Fault) : Code → Prop
  | .vals es => es ≠ [] ∧ ∀ e ∈ es, e.eval σ = .error f
  | .cond _ => False

theorem Code.Fails.eval {σ : Store} {f : Fault} {c : Code} (h : c.Fails σ f) : c.eval σ = .error f := by
  cases c with
  | cond => exact h.elim
  | vals es =>
    cases es with
    | nil => exact absurd rfl h.1
    | cons e es => simp only [Code.eval, evalArgs, h.2 e (.head _), bind, Except.bind]

theorem rowAt_cases (xs : List Elem) (k : Int) :
    (∃ x, rowAt xs k = some x ∧ ¬ k < 0 ∧ xs[k.toNat]? = some x ∧ ∀ c : List Int, c.length = xs.length → inBounds c k = true) ∨
      rowAt xs k = none ∧ ∀ c : List Int, c.length = xs.length → inBounds c k = false := by
  unfold rowAt
  by_cases hk : k < 0
  · exact .inr ⟨by simp [hk], fun c _ => by simp [inBounds]; omega⟩
  · by_cases h : k.toNat < xs.length
    · exact .inl ⟨xs[k.toNat], by simp [hk, h], hk, by simp [h], fun c hc => by simp [inBounds]; omega⟩
    · exact .inr ⟨by simp [hk]; omega, fun c hc => by simp [inBounds]; omega⟩

/-- Element `k` of each column. -/
theorem cols_getI {t : Ty} {xs : List Elem} {k : Int} {x : Elem} (hk : ¬ k < 0) (hx : xs[k.toNat]? = some x) :
    (cols t xs).map (getI · k) = x.ints t := by
  rw [← cols_at hx]
  exact List.map_congr_left fun c _ => by simp only [getI, hk, ite_false]

theorem idxs_eval {σ : Store} {i : AExp} {k : Int} (hi : i.eval σ = .ok (.int k)) : ∀ {es : List AExp} {cs : List (List Int)},
    evalArgs σ es = .ok (cs.map .arr) →
    ((∀ c ∈ cs, inBounds c k = true) → evalArgs σ (es.map (.idx · i)) = .ok ((cs.map (getI · k)).map .int)) ∧
    ((∀ c ∈ cs, inBounds c k = false) → ∀ e ∈ es, (AExp.idx e i).eval σ = .error .bounds)
  | [], cs, h => by
    simp only [evalArgs, Except.ok.injEq, List.nil_eq, List.map_eq_nil_iff] at h
    subst h
    exact ⟨fun _ => rfl, by simp⟩
  | e :: es, [], h => by obtain ⟨_, _, h, _⟩ := evalArgs_cons h; simp at h
  | e :: es, c :: cs, h => by
    obtain ⟨_, _, h0, h1, h2⟩ := evalArgs_cons h
    simp only [List.map_cons, List.cons.injEq] at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨h3, h4⟩ := idxs_eval hi h2
    constructor
    · intro hb
      simp only [List.map_cons, evalArgs, AExp.eval, h1, hi, Res.arr, Res.int, bind, Except.bind, hb c (.head _), ite_true,
        h3 fun d hd => hb d (.tail _ hd)]
    · intro hb d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · simp only [AExp.eval, h1, hi, Res.arr, Res.int, bind, Except.bind, hb c (.head _)]
        rfl
      · exact h4 (fun d hd => hb d (.tail _ hd)) d hd

/-- Variables for columns hold arrays. -/
theorem columns_eval {σ : Store} : ∀ {es : List AExp} {ts : List Troth.Ty}, Kinds σ es (ts.map column) →
    es.all AExp.simple = true → ∃ cs : List (List Int), evalArgs σ es = .ok (cs.map .arr)
  | [], _, _, _ => ⟨[], rfl⟩
  | _ :: _, [], h, _ => h.elim
  | e :: es, t :: ts, h, hs => by
    obtain ⟨vs, h1⟩ := evalArgs_simple (σ := σ) hs
    obtain ⟨v, ws, rfl, h2, _⟩ := evalArgs_cons h1
    simp only [List.all_cons, Bool.and_eq_true] at hs
    obtain ⟨cs, h3⟩ := columns_eval h.2 hs.2
    have := h.1 v h2
    cases v with
    | int => cases t <;> simp [column, kind] at this
    | arr c => exact ⟨c :: cs, by simp only [evalArgs, h2, h3, bind, Except.bind, List.map_cons]⟩

theorem Ty.flat_leaves : ∀ {t : Ty}, t.flat = true → ∀ l ∈ t.leaves, ∃ lo hi, l = .int lo hi := by
  intro t
  induction t with
  | pair a b iha ihb =>
    intro h l hl
    simp only [Ty.flat, Bool.and_eq_true] at h
    exact (List.mem_append.mp hl).elim (iha h.1 l) (ihb h.2 l)
  | sum a b iha ihb =>
    intro h l hl
    simp only [Ty.flat, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨0, 1, rfl⟩
    · exact (List.mem_append.mp hl).elim (iha h.1 l) (ihb h.2 l)
  | _ => simp [Ty.flat, Ty.leaves]

theorem idxs_kinds {σ : Store} {i : AExp} : ∀ {es : List AExp} {ts : List Troth.Ty}, es.length = ts.length →
    (∀ t ∈ ts, ∃ lo hi, t = .int lo hi) → Kinds σ (es.map (.idx · i)) ts
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | e :: es, t :: ts, h, ht => by
    refine ⟨fun v hv => ?_, idxs_kinds (by simpa using h) fun t h => ht t (.tail _ h)⟩
    obtain ⟨lo, hi, rfl⟩ := ht t (.head _)
    simp only [AExp.eval, bind, Except.bind] at hv
    split at hv <;> try simp only [reduceCtorEq] at hv
    split at hv <;> try simp only [reduceCtorEq] at hv
    split at hv <;> simp only [Except.ok.injEq, reduceCtorEq] at hv
    subst hv
    rfl

/-- An element of an array of structs. All of its code has the same fault, if any. -/
theorem Prim.row_run {σ : Store} {es : List AExp} {t u : Ty} {c : Code} (h : Prim.row.code es t = some c)
    (hu : Prim.row.ty t = some u) (hk : Kinds σ es t.leaves) :
    c.kinds σ u ∧ (∀ v, v.like t = true → evalArgs σ es = .ok (v.leaves t) →
      (∃ w, Prim.row.eval v = some (.ok w) ∧ w.like u = true ∧ c.eval σ = .ok (w.leaves u)) ∨
        ∃ f, Prim.row.eval v = some (.error f) ∧ c.Fails σ f) ∧
      ∀ f, evalArgs σ es = .error f → c.Fails σ f := by
  simp only [Prim.code] at h
  split at h <;> try simp only [reduceCtorEq] at h
  next u' lo hi =>
  split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, Ty.row, bne_iff_ne, reduceCtorEq] at h
  next i hd =>
  obtain ⟨⟨⟨hf, hw⟩, hs⟩, rfl⟩ := h
  simp only [Prim.ty, Option.some.injEq] at hu
  subst hu
  have he : es = es.take u'.width ++ [i] := by rw [← hd, List.take_append_drop]
  generalize es.take u'.width = cs at he hs
  subst he
  have hl : cs.length = u'.leaves.length := by
    have := hk.length
    simp only [Ty.leaves, List.length_append, List.length_map, List.length_singleton] at this
    omega
  have hk' : Kinds σ cs (u'.leaves.map column) := by
    have := (Kinds.take (ts := u'.leaves.map column) hk).1
    rwa [List.length_map, ← hl, List.take_left] at this
  have hc : cs.map (AExp.idx · i) ≠ [] := by
    rw [Ty.leaves_length] at hl
    cases cs with
    | nil => exact absurd hl.symm hw
    | cons => simp
  obtain ⟨ds, h1⟩ := columns_eval hk' hs
  refine ⟨idxs_kinds hl (Ty.flat_leaves hf), ?_, ?_⟩
  · intro v hv h
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    obtain ⟨xs, rfl, _, hx⟩ := Val.like_rows hx
    obtain ⟨k, rfl⟩ := Val.like_int hy
    simp only [evalArgs_append, h1, Except.bind, Val.leaves] at h
    cases h2 : evalArgs σ [i] with
    | error => simp [h2] at h
    | ok w =>
    simp only [h2, Except.ok.injEq] at h
    obtain ⟨e1, e2⟩ := List.append_inj' h (by
      obtain ⟨_, _, rfl, _, h3⟩ := evalArgs_cons h2
      simp only [evalArgs, Except.ok.injEq] at h3
      simp [← h3])
    subst e2
    rw [e1] at h1
    obtain ⟨h3, h4⟩ := idxs_eval (eval_one h2) h1
    simp only [Prim.eval]
    rcases rowAt_cases xs k with ⟨x, r1, r2, r3, r4⟩ | ⟨r1, r2⟩ <;> rw [r1]
    · obtain ⟨l1, l2⟩ := Elem.val_like (hx x (List.mem_of_getElem? r3)) hf
      exact .inl ⟨_, rfl, l1, by rw [Code.eval, h3 fun c hc => r4 c (cols_length hc), cols_getI r2 r3, l2]⟩
    · refine .inr ⟨_, rfl, hc, fun e h => ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
      exact h4 (fun c hc => r2 c (cols_length hc)) d hd
  · intro f h
    refine ⟨hc, fun e he => ?_⟩
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp he
    have h2 : i.eval σ = .error f := by
      simp only [evalArgs_append, h1, Except.bind, evalArgs, bind] at h
      cases h2 : i.eval σ with
      | error => simpa [h2] using h
      | ok => simp [h2] at h
    have : ∀ {es : List AExp} {ds : List (List Int)}, evalArgs σ es = .ok (ds.map .arr) → ∀ d ∈ es, ∃ x, d.eval σ = .ok (.arr x) := by
      intro es
      induction es with
      | nil => simp
      | cons e es ih =>
        intro ds h d hd
        obtain ⟨v, ws, h0, h1, h2⟩ := evalArgs_cons h
        cases ds with
        | nil => simp at h0
        | cons x ds =>
          simp only [List.map_cons, List.cons.injEq] at h0
          rcases List.mem_cons.mp hd with rfl | hd
          · exact ⟨x, by rw [h1, h0.1]⟩
          · exact ih (by rw [h2, h0.2]) d hd
    obtain ⟨x, h3⟩ := this h1 d hd
    simp only [AExp.eval, h3, h2, Res.arr, Res.int, bind, Except.bind]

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
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    -- The first column is as long as the array.
    have key : ∀ {a : AExp} {xs : List Int} {n : Nat}, a.eval σ = .ok (.arr xs) → xs.length = n →
        (Code.vals [.len a]).kinds σ (.int 0 maxLen) ∧ PrimAgree (some (.ok (.int n))) (.int 0 maxLen) (.vals [.len a]) σ := by
      intro a xs n h1 hn
      refine ⟨⟨fun v hv => ?_, trivial⟩, .inl ⟨_, rfl, rfl, ?_⟩⟩
      · simp only [AExp.eval, h1, Res.arr, bind, Except.bind, Except.ok.injEq] at hv
        subst hv
        rfl
      · simp only [Code.eval, evalArgs, AExp.eval, h1, Res.arr, bind, Except.bind, Val.leaves, hn]
    simp only [Prim.code] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    · subst h
      obtain ⟨xs, rfl⟩ := Val.like_arr hv
      exact key (eval_one he) rfl
    · obtain ⟨_, rfl⟩ := h
      obtain ⟨xs, rfl, _⟩ := Val.like_rows hv
      obtain ⟨w, ws, h0, h1, _⟩ := evalArgs_cons he
      obtain ⟨c, cs, h2, rfl, _⟩ := List.map_eq_cons_iff.mp h0
      exact key h1 (cols_length (by rw [h2]; exact .head _))
  | row =>
    obtain ⟨h1, h2, _⟩ := Prim.row_run h hu hk
    exact ⟨h1, (h2 v hv he).imp id fun ⟨f, h3, h4⟩ => ⟨f, h3, h4.eval⟩⟩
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
  | fill | collect | fillRows | collectRows => simp [Prim.code] at h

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
  | cast lo hi =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    simp only [Prim.ty, Option.some.injEq] at hu
    subst hu
    simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, one he, Res.int, bind, Except.bind]
  | len =>
    simp only [Prim.code] at h
    split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
    · subst h
      simp only [Prim.ty, Option.some.injEq] at hu
      subst hu
      simp [Code.kinds, Ty.leaves, Kinds, Code.eval, evalArgs, AExp.eval, one he, Res.arr, bind, Except.bind]
    · obtain ⟨vs, h1⟩ := evalArgs_simple (σ := σ) h.1
      rw [h1] at he
      simp at he
  | row =>
    obtain ⟨h1, _, h2⟩ := Prim.row_run h hu hk
    exact ⟨h1, (h2 f he).eval⟩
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
  | fill | collect | fillRows | collectRows => simp [Prim.code] at h

/-! ## Expressions -/

theorem Val.truth?_int (n : Int) : (Val.int n).truth? = some (n != 0) := rfl

/-- What `Exp.code_run` says, and that parts of an element of an array of structs all have the same fault. -/
theorem Exp.code_together {C : Ctx} {env : Env} {σ : Store} (R : C.Rel E env σ) (call : Nat → List Val → End)
    (holds : Spec → Env → Bool) (n : Nat) :
    ∀ (e : Exp) {c : Code} {t : Ty}, e.code C = some c → e.ty C = some t → Agree (e.run call holds n env) env t c σ ∧
      (e.ofRow = true → ∀ f, c.eval σ = .error f → c.Fails σ f) := by
  intro e
  induction e with
  | unit =>
    intro c t h ht
    simp only [Exp.code, Exp.ty, Option.some.injEq] at h ht
    subst h ht
    exact ⟨⟨trivial, .inl ⟨.unit, rfl, rfl, rfl⟩⟩, by simp [Exp.ofRow]⟩
  | lit k =>
    intro c t h ht
    simp only [Exp.code, Exp.ty, Option.some.injEq] at h ht
    subst h ht
    refine ⟨⟨⟨fun v hv => ?_, trivial⟩, .inl ⟨.int k, rfl, rfl, rfl⟩⟩, by simp [Exp.ofRow]⟩
    simp only [AExp.eval, Except.ok.injEq] at hv
    subst hv
    rfl
  | var x =>
    intro c t h ht
    simp only [Exp.ty] at ht
    simp only [Exp.code, ht, bind, Option.bind_some, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2⟩ := R.var x t ht
    exact ⟨⟨kinds_vars h1 h2, .inl ⟨_, rfl, h1, by rw [Code.eval, evalArgs_vars, h2]⟩⟩, by simp [Exp.ofRow]⟩
  | pair a b iha ihb =>
    intro c t h ht
    simp only [Exp.ty, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ht
    obtain ⟨ta, hta, tb, htb, rfl⟩ := ht
    simp only [Exp.code] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    next es fs ha hb =>
    subst h
    obtain ⟨⟨ka, iha⟩, _⟩ := iha ha hta
    obtain ⟨⟨kb, ihb⟩, _⟩ := ihb hb htb
    refine ⟨⟨ka.append kb, ?_⟩, by simp [Exp.ofRow]⟩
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
    obtain ⟨⟨ka, iha⟩, one⟩ := iha ha hta
    have hk := (Kinds.take ka).1
    rw [Ty.leaves_length] at hk
    -- Leaving out the other part doesn't lose a fault.
    have fails : ∀ f, evalArgs σ es = .error f → (Code.vals (es.take s.width)).Fails σ f := by
      intro f h3
      rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · obtain ⟨vs, h4⟩ := evalArgs_simple (σ := σ) hs
        rw [h4] at h3
        simp at h3
      · simp only [Bool.and_eq_true, bne_iff_ne] at hs
        refine ⟨fun h => hs.2 ?_, fun e he => (one hs.1 f h3).2 e (List.mem_of_mem_take he)⟩
        have := hk.length
        rwa [h, Ty.leaves_length, List.length_nil, eq_comm] at this
    refine ⟨⟨hk, ?_⟩, fun _ f h3 => ?_⟩
    case refine_2 =>
      rcases iha with ⟨v, h1, h2, h4⟩ | ⟨g, h1, h4⟩
      · simp only [Code.eval, (evalArgs_take _ h4).1, reduceCtorEq] at h3
      · have := (fails g h4).eval
        rw [h3] at this
        cases this
        exact fails f h4
    rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h2
      refine .inl ⟨x, by simp [Exp.run, h1, Out.andThen, Val.fst], hx, ?_⟩
      show evalArgs σ (es.take s.width) = _
      rw [← Val.width hx, (evalArgs_take _ h3).1, Val.leaves, List.take_left]
    · exact .inr ⟨f, by simp [Exp.run, h1, Out.andThen], (fails f h3).eval⟩
  | snd a iha =>
    intro c t h ht
    simp only [Exp.code] at h
    split at h <;> try simp only [reduceCtorEq] at h
    next es s u ha hta =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hs, rfl⟩ := h
    simp only [Exp.ty, hta, Option.some.injEq] at ht
    subst ht
    obtain ⟨⟨ka, iha⟩, one⟩ := iha ha hta
    have hk := (Kinds.take ka).2
    rw [Ty.leaves_length] at hk
    -- Leaving out the other part doesn't lose a fault.
    have fails : ∀ f, evalArgs σ es = .error f → (Code.vals (es.drop s.width)).Fails σ f := by
      intro f h3
      rcases Bool.or_eq_true_iff.mp hs with hs | hs
      · obtain ⟨vs, h4⟩ := evalArgs_simple (σ := σ) hs
        rw [h4] at h3
        simp at h3
      · simp only [Bool.and_eq_true, bne_iff_ne] at hs
        refine ⟨fun h => hs.2 ?_, fun e he => (one hs.1 f h3).2 e (List.mem_of_mem_drop he)⟩
        have := hk.length
        rwa [h, Ty.leaves_length, List.length_nil, eq_comm] at this
    refine ⟨⟨hk, ?_⟩, fun _ f h3 => ?_⟩
    case refine_2 =>
      rcases iha with ⟨v, h1, h2, h4⟩ | ⟨g, h1, h4⟩
      · simp only [Code.eval, (evalArgs_take _ h4).2, reduceCtorEq] at h3
      · have := (fails g h4).eval
        rw [h3] at this
        cases this
        exact fails f h4
    rcases iha with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
    · obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h2
      refine .inl ⟨y, by simp [Exp.run, h1, Out.andThen, Val.snd], hy, ?_⟩
      show evalArgs σ (es.drop s.width) = _
      rw [← Val.width hx, (evalArgs_take _ h3).2, Val.leaves, List.drop_left]
    · exact .inr ⟨f, by simp [Exp.run, h1, Out.andThen], (fails f h3).eval⟩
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
      obtain ⟨⟨⟨lo, hi, rfl⟩, iha⟩, _⟩ := iha ha hta
      refine ⟨⟨⟨_, _, rfl⟩, ?_⟩, by simp [Exp.ofRow]⟩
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
      obtain ⟨⟨ka, iha⟩, _⟩ := iha ha hta
      refine ⟨?_, fun hr f hc => ?_⟩
      case refine_2 =>
        simp only [Exp.ofRow, beq_iff_eq] at hr
        subst hr
        obtain ⟨_, h4, h5⟩ := Prim.row_run h ht ka
        rcases iha with ⟨v, _, h2, h3⟩ | ⟨g, _, h3⟩
        · rcases h4 v h2 h3 with ⟨w, _, _, h6⟩ | ⟨g, _, h6⟩
          · rw [h6] at hc
            simp at hc
          · have := h6.eval
            rw [hc] at this
            cases this
            exact h6
        · have := (h5 g h3).eval
          rw [hc] at this
          cases this
          exact h5 f h3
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
    refine ⟨⟨⟨_, _, rfl⟩, ?_⟩, by simp [Exp.ofRow]⟩
    simp only [Exp.run, Code.eval, BExp.eval, bind]
    rcases cond_run (iha ha hta).1 hx with ⟨m, h1, h2⟩ | ⟨f, h1, h2⟩
    · rcases cond_run (ihb hb htb).1 hy with ⟨k, h3, h4⟩ | ⟨f, h3, h4⟩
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
    refine ⟨⟨⟨_, _, rfl⟩, ?_⟩, by simp [Exp.ofRow]⟩
    simp only [Exp.run, Code.eval, BExp.eval, bind]
    rcases cond_run (iha ha hta).1 hx with ⟨m, h1, h2⟩ | ⟨f, h1, h2⟩
    · rcases cond_run (ihb hb htb).1 hy with ⟨k, h3, h4⟩ | ⟨f, h3, h4⟩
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

theorem Exp.code_run {C : Ctx} {env : Env} {σ : Store} (R : C.Rel E env σ) (call : Nat → List Val → End)
    (holds : Spec → Env → Bool) (n : Nat) (e : Exp) {c : Code} {t : Ty} (hc : e.code C = some c) (ht : e.ty C = some t) :
    Agree (e.run call holds n env) env t c σ := (Exp.code_together R call holds n e hc ht).1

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
