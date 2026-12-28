import Troth.Lower

/-!
# Lowered specifications mean the same

`Spec.lower_eval` says that the formula or term of a specification has the value that `Spec.eval` gives.
-/

namespace Troth

theorem getD_append_shift {xs ys zs : List Int} {i : Nat} :
    (xs ++ ys ++ zs).getD (if i < xs.length then i else i + ys.length) 0 = (xs ++ zs).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD]
  split
  · next h => rw [List.append_assoc, List.getElem?_append_left h, List.getElem?_append_left h]
  · next h =>
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by omega)]
    congr 2
    simp only [List.length_append]
    omega

theorem Term.eval_shift {α : Var → Val} {xs ys zs : List Int} : ∀ t : Term,
    (t.shift xs.length ys.length).eval α (xs ++ ys ++ zs) = t.eval α (xs ++ zs) := by
  intro t
  induction t with
  | bvar i => simp only [Term.shift, Term.eval, getD_append_shift]
  | _ => simp_all [Term.shift, Term.eval]

theorem Form.eval_shift {α : Var → Val} {ys zs : List Int} : ∀ (p : Form) (xs : List Int),
    (p.shift xs.length ys.length).eval α (xs ++ ys ++ zs) = p.eval α (xs ++ zs) := by
  intro p
  induction p with
  | all lo hi p ih =>
    intro xs
    simp only [Form.shift, Form.eval, Term.eval_shift]
    congr 1
    funext k
    exact ih (k :: xs)
  | _ => intro xs; simp_all only [Form.shift, Form.eval, Term.eval_shift]

namespace Src

def LVal.eval (α : Var → Troth.Val) (ρ : List Int) : LVal → Val
  | .unit => .unit
  | .int t => .int (t.eval α ρ).toInt
  | .arr t => .arr (t.eval α ρ).toArr
  | .bool p => ofBool (p.eval α ρ)
  | .pair a b => .pair (a.eval α ρ) (b.eval α ρ)

def Cases.eval (α : Var → Troth.Val) (ρ : List Int) : Cases → Val
  | .one v => v.eval α ρ
  | .ite p a b => if p.eval α ρ then a.eval α ρ else b.eval α ρ

@[simp] theorem truth_ofBool (b : Bool) : (ofBool b).truth = b := by cases b <;> rfl
@[simp] theorem coreInt (n : Int) : (Troth.Val.int n).toInt = n := rfl
@[simp] theorem toInt_int (n : Int) : (Val.int n).toInt = n := rfl
@[simp] theorem toArr_arr (xs : List Int) : (Val.arr xs).toArr = xs := rfl

theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b := by cases a <;> cases b <;> simp [ofBool]

variable {α : Var → Troth.Val} {ρ : List Int}

theorem LVal.eval_shift {ys zs : List Int} : ∀ v : LVal, (v.shift ys.length).eval α (ys ++ zs) = v.eval α zs := by
  intro v
  induction v with
  | int t => simpa [LVal.shift, LVal.eval] using congrArg (Val.int ·.toInt) (Term.eval_shift (α := α) (xs := []) t)
  | arr t => simpa [LVal.shift, LVal.eval] using congrArg (Val.arr ·.toArr) (Term.eval_shift (α := α) (xs := []) t)
  | bool p => simpa [LVal.shift, LVal.eval] using congrArg ofBool (Form.eval_shift (α := α) p [])
  | _ => simp_all [LVal.shift, LVal.eval]

theorem Cases.bind_eval {k : LVal → Option Cases} : ∀ {c d : Cases}, c.bind k = some d →
    ∃ v e, k v = some e ∧ c.eval α ρ = v.eval α ρ ∧ d.eval α ρ = e.eval α ρ := by
  intro c
  induction c with
  | one v => intro d h; exact ⟨v, d, h, rfl, rfl⟩
  | ite p a b iha ihb =>
    intro d h
    simp only [Cases.bind, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Cases.eval]
    split
    · exact iha ha
    · exact ihb hb

theorem both_eval {a b : Option Cases} {k : LVal → LVal → Option Cases} {d : Cases} (h : both a b k = some d) :
    ∃ c c' v w e, a = some c ∧ b = some c' ∧ k v w = some e ∧ c.eval α ρ = v.eval α ρ ∧
      c'.eval α ρ = w.eval α ρ ∧ d.eval α ρ = e.eval α ρ := by
  simp only [both, bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, rfl, h⟩ := h
  obtain ⟨v, e, hv, h1, h2⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
  simp only [Option.bind_eq_some_iff] at hv
  obtain ⟨c', hb, hv⟩ := hv
  obtain ⟨w, e', hw, h3, h4⟩ := Cases.bind_eval (α := α) (ρ := ρ) hv
  exact ⟨c, c', v, w, e', rfl, hb, hw, h1, h3, h2.trans h4⟩

theorem formula_eval {p : Option Form} {d : Cases} (h : formula p = some d) :
    ∃ q, p = some q ∧ d.eval α ρ = ofBool (q.eval α ρ) := by
  simp only [formula, Option.map_eq_some_iff] at h
  obtain ⟨q, rfl, rfl⟩ := h
  exact ⟨q, rfl, rfl⟩

theorem LVal.form_eval {v : LVal} {p : Form} (h : v.form = some p) : p.eval α ρ = (v.eval α ρ).truth := by
  unfold LVal.form at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h
  · simp [LVal.eval]
  · rfl
  · simp only [Form.eval, LVal.eval, Val.truth, Cmp.eval, Term.eval, toInt_int, Troth.Val.toInt, bne]
    rfl

theorem imps_eval {gs : List Form} : ∀ {p : Form},
    (gs.foldl (fun q g => .imp g q) p).eval α ρ = (!gs.all (·.eval α ρ) || p.eval α ρ) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro p
    simp only [List.foldl_cons, ih, Form.eval, List.all_cons]
    cases g.eval α ρ <;> simp

theorem Cases.under_eval : ∀ {c : Cases} {gs : List Form} {p : Form}, c.under gs = some p →
    p.eval α ρ = (!gs.all (·.eval α ρ) || (c.eval α ρ).truth) := by
  intro c
  induction c with
  | one v =>
    intro gs p h
    simp only [Cases.under, Option.map_eq_some_iff] at h
    obtain ⟨q, hq, rfl⟩ := h
    rw [imps_eval, LVal.form_eval hq]
    rfl
  | ite q a b iha ihb =>
    intro gs p h
    simp only [Cases.under, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Form.eval, Cases.eval, iha ha, ihb hb, List.all_cons]
    cases q.eval α ρ <;> simp

theorem Cases.form_eval {c : Cases} {p : Form} (h : c.form = some p) : p.eval α ρ = (c.eval α ρ).truth := by
  simpa using Cases.under_eval h

theorem LVal.same_eval : ∀ {v w : LVal} {p : Form}, v.same w = some p →
    p.eval α ρ = decide (v.eval α ρ = w.eval α ρ) := by
  intro v
  induction v with
  | pair a b iha ihb =>
    intro w p h
    cases w <;> simp only [LVal.same, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨p', ha, q', hb, rfl⟩ := h
    simp only [Form.eval, LVal.eval, iha ha, ihb hb, Val.pair.injEq, Bool.decide_and]
  | bool q =>
    intro w p h
    cases w with
    | bool r =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, ofBool_inj]
      cases q.eval α ρ <;> cases r.eval α ρ <;> rfl
    | int t =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, Cmp.eval, Term.eval, coreInt, ofBool, Val.int.injEq]
      cases q.eval α ρ <;> simp [eq_comm]
    | _ => simp [LVal.same] at h
  | int t =>
    intro w p h
    cases w with
    | bool q =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, Cmp.eval, Term.eval, coreInt, ofBool, Val.int.injEq]
      rw [Bool.eq_iff_iff]
      cases q.eval α ρ <;> simp <;> exact ⟨of_decide_eq_true, fun h => decide_eq_true h⟩
    | int u =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, Cmp.eval, Val.int.injEq]
    | _ => simp [LVal.same] at h
  | arr t =>
    intro w p h
    cases w with
    | arr u =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, Val.arr.injEq]
    | _ => simp [LVal.same] at h
  | unit =>
    intro w p h
    cases w with
    | unit =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      rfl
    | _ => simp [LVal.same] at h

/-- `K` describes the view `V`. -/
structure Scope.Models (K : Scope) (α : Var → Troth.Val) (ρ : List Int) (V : View) : Prop where
  vars : ∀ x v, K.vars[x]? = some v → ∀ ρ, v.eval α ρ = V.vars.get x
  old : ∀ x v, K.old[x]? = some v → ∀ ρ, v.eval α ρ = V.old.get x
  result : ∀ v, K.result = some v → ∀ ρ, v.eval α ρ = V.result
  depth : V.bound.length = K.depth
  outer : ∃ ρ₀, ρ = V.bound ++ ρ₀ ∧ ∀ v, K.arg = some v → v.eval α ρ₀ = V.arg

theorem Spec.lower_eval : ∀ (s : Spec) {K : Scope} {ρ : List Int} {V : View} {c : Cases},
    s.lower K = some c → K.Models α ρ V → c.eval α ρ = s.eval V := by
  intro s
  induction s with
  | unit | lit => intro K ρ V c h _; simp only [Spec.lower, Option.some.injEq] at h; subst h; rfl
  | var x =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    exact M.vars x v h ρ
  | old x =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    exact M.old x v h ρ
  | result =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.map_eq_map, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    exact M.result v h ρ
  | bound i =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hi, rfl⟩ := h
    obtain ⟨ρ₀, rfl, _⟩ := M.outer
    rw [← M.depth] at hi
    simp only [Cases.eval, LVal.eval, Term.eval, Troth.Val.toInt, Spec.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]
  | arg =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.map_eq_some_iff] at h
    obtain ⟨v, h, rfl⟩ := h
    obtain ⟨ρ₀, rfl, ha⟩ := M.outer
    rw [Cases.eval, ← M.depth, LVal.eval_shift, ha v h]
    rfl
  | pair a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, v, w, e, h1, h2, h3, e1, e2, e3⟩ := both_eval (α := α) (ρ := ρ) h
    simp only [Option.some.injEq] at h3
    subst h3
    rw [e3, Spec.eval, ← iha h1 M, ← ihb h2 M, e1, e2]
    rfl
  | fst a iha | snd a iha | len a iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨v, e, h3, e1, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3
    subst h3
    rw [e3, Spec.eval, ← iha h1 M, e1]
    rfl
  | bin op a b iha ihb | idx a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, v, w, e, h1, h2, h3, e1, e2, e3⟩ := both_eval (α := α) (ρ := ρ) h
    split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3
    subst h3
    rw [e3, Spec.eval, ← iha h1 M, ← ihb h2 M, e1, e2]
    rfl
  | cmp op a b iha ihb | perm a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, v, w, e, h1, h2, h3, e1, e2, e3⟩ := both_eval (α := α) (ρ := ρ) h
    split at h3 <;> try simp only [reduceCtorEq] at h3
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    simp only [Option.some.injEq] at h4
    subst h4
    rw [e3, e4, Spec.eval, ← iha h1 M, ← ihb h2 M, e1, e2]
    rfl
  | same a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, v, w, e, h1, h2, h3, e1, e2, e3⟩ := both_eval (α := α) (ρ := ρ) h
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    rw [e3, e4, Spec.eval, ← iha h1 M, ← ihb h2 M, e1, e2, LVal.same_eval h4]
  | not p ih =>
    intro K ρ V c h M
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨c1, h1, q', h2, rfl⟩ := h4
    simp only [e4, Spec.eval, Form.eval, Cases.form_eval h2, ih h1 M]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro K ρ V c h M
    obtain ⟨r, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨c1, h1, q', h2, c2, h3, r', h5, rfl⟩ := h4
    simp only [e4, Spec.eval, Form.eval, Cases.form_eval h2, Cases.form_eval h5, ihp h1 M, ihq h3 M]
  | ite p a b ihp iha ihb =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c1, h1, p', h2, a', ha, b', hb, rfl⟩ := h
    simp only [Cases.eval, Spec.eval, Cases.form_eval h2, ihp h1 M, iha ha M, ihb hb M]
  | all lo hi p ihl ihh ihp =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨cp, hp, body, hb, h⟩ := h
    obtain ⟨c1, c2, v, w, e, h1, h2, h3, e1, e2, e3⟩ := both_eval (α := α) (ρ := ρ) h
    split at h3 <;> try simp only [reduceCtorEq] at h3
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    simp only [Option.some.injEq] at h4
    subst h4
    rw [e3, e4, Spec.eval, ← ihl h1 M, ← ihh h2 M, e1, e2]
    simp only [Form.eval, LVal.eval, toInt_int]
    congr 2
    funext k
    rw [Cases.form_eval hb, ihp hp]
    obtain ⟨ρ₀, rfl, ha⟩ := M.outer
    exact ⟨M.vars, M.old, M.result, by simp [M.depth], ρ₀, rfl, ha⟩
  | app f a ihf iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨v, e, h3, e1, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    rw [e3, Spec.eval, ihf h3]
    refine ⟨by simp, by simp, by simp, rfl, ρ, rfl, ?_⟩
    intro v' hv
    simp only [Option.some.injEq] at hv
    subst hv
    rw [← iha h1 M, e1]

theorem Spec.form_eval {s : Spec} {K : Scope} {V : View} {p : Form} (h : s.form K = some p) (M : K.Models α [] V) :
    p.eval α [] = true ↔ s.holds V := by
  simp only [Spec.form, bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  rw [Cases.form_eval h2, Spec.lower_eval s h1 M, Spec.holds]

end Src
end Troth
