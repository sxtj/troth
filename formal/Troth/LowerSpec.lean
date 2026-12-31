import Troth.Columns

/-!
# Lowered specifications mean the same

`Spec.lower_is` says that the formula or term of a specification has the value that `Spec.eval` gives. That needs the
columns of an array of structs to be equally long, and to have 0 for the side of a sum that isn't there. So the proof carries
along that they are the columns of some array, as `LVal.Good`.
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
  | perm as bs => intro xs; simp only [Form.shift, Form.eval, List.map_map, Function.comp_def, Term.eval_shift]
  | _ => intro xs; simp_all only [Form.shift, Form.eval, Term.eval_shift]

namespace Src

def LVal.eval (α : Var → Troth.Val) (ρ : List Int) : LVal → Val
  | .unit => .unit
  | .int t => .int (t.eval α ρ).toInt
  | .arr t => .arr (t.eval α ρ).toArr
  | .bool p => ofBool (p.eval α ρ)
  | .pair a b => .pair (a.eval α ρ) (b.eval α ρ)
  | .inl a => .inl (a.eval α ρ)
  | .inr b => .inr (b.eval α ρ)
  | .sum p a b => if p.eval α ρ then .inl (a.eval α ρ) else .inr (b.eval α ρ)
  | .rows t cs => .rows (rowsOf t (cs.map fun c => (c.eval α ρ).toArr))

/-- What stands for an array of structs in it are the columns of an array. -/
def LVal.Good (α : Var → Troth.Val) (ρ : List Int) : LVal → Prop
  | .pair a b => a.Good α ρ ∧ b.Good α ρ
  | .inl a | .inr a => a.Good α ρ
  | .sum p a b => if p.eval α ρ then a.Good α ρ else b.Good α ρ
  | .rows t cs => ∃ xs, Rows t xs ∧ cs.map (fun c => (c.eval α ρ).toArr) = cols t xs
  | _ => True

/-- The case that holds. -/
def Cases.pick (α : Var → Troth.Val) (ρ : List Int) : Cases → LVal
  | .one v => v
  | .ite p a b => if p.eval α ρ then a.pick α ρ else b.pick α ρ

def Cases.eval (α : Var → Troth.Val) (ρ : List Int) (c : Cases) : Val := (c.pick α ρ).eval α ρ

def Cases.Good (α : Var → Troth.Val) (ρ : List Int) (c : Cases) : Prop := (c.pick α ρ).Good α ρ

@[simp] theorem truth_ofBool (b : Bool) : (ofBool b).truth = b := by cases b <;> rfl
@[simp] theorem coreInt (n : Int) : (Troth.Val.int n).toInt = n := rfl
@[simp] theorem toInt_int (n : Int) : (Val.int n).toInt = n := rfl
@[simp] theorem toArr_arr (xs : List Int) : (Val.arr xs).toArr = xs := rfl

theorem ofBool_inj {a b : Bool} : ofBool a = ofBool b ↔ a = b := by cases a <;> cases b <;> simp [ofBool]

variable {α : Var → Troth.Val} {ρ : List Int}

theorem LVal.eval_shift {ys zs : List Int} : ∀ v : LVal, (v.shift ys.length).eval α (ys ++ zs) = v.eval α zs ∧
    ((v.shift ys.length).Good α (ys ++ zs) ↔ v.Good α zs) := by
  have term : ∀ t : Term, (t.shift 0 ys.length).eval α (ys ++ zs) = t.eval α zs := fun t => by
    simpa using Term.eval_shift (α := α) (xs := []) t
  have form : ∀ p : Form, (p.shift 0 ys.length).eval α (ys ++ zs) = p.eval α zs := fun p => by
    simpa using Form.eval_shift (α := α) p []
  intro v
  induction v with
  | int t | arr t => simp only [LVal.shift, LVal.eval, LVal.Good, term, and_self]
  | bool p => simp only [LVal.shift, LVal.eval, LVal.Good, form, and_self]
  | sum p a b iha ihb =>
    simp only [LVal.shift, LVal.eval, LVal.Good, form, iha.1, ihb.1, true_and]
    split
    · exact iha.2
    · exact ihb.2
  | rows t cs =>
    simp only [LVal.shift, LVal.eval, LVal.Good, List.map_map, Function.comp_def, term, and_self]
  | _ => simp_all [LVal.shift, LVal.eval, LVal.Good]

theorem mem_of_lookup {p : Form} {b : Bool} {gs : List (Form × Bool)} (h : gs.lookup p = some b) : (p, b) ∈ gs := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem Cases.prune_pick : ∀ {c : Cases} {gs : List (Form × Bool)}, (∀ g ∈ gs, g.1.eval α ρ = g.2) →
    (c.prune gs).pick α ρ = c.pick α ρ := by
  intro c
  induction c with
  | one v => intro _ _; rfl
  | ite p a b iha ihb =>
    intro gs h
    simp only [Cases.prune, Cases.pick]
    split
    case h_1 e => simp only [h _ (mem_of_lookup e), ite_true, iha h]
    case h_2 e => simp only [h _ (mem_of_lookup e), Bool.false_eq_true, ite_false, ihb h]
    case h_3 =>
      simp only [Cases.pick]
      split
      case isTrue hp => exact iha (by simpa [hp] using h)
      case isFalse hp => exact ihb (by simpa [hp] using h)

theorem Cases.each_eval {k : LVal → Option Cases} : ∀ {c d : Cases}, c.each k = some d →
    ∃ e, k (c.pick α ρ) = some e ∧ d.pick α ρ = e.pick α ρ := by
  intro c
  induction c with
  | one v => intro d h; exact ⟨d, h, rfl⟩
  | ite p a b iha ihb =>
    intro d h
    simp only [Cases.each, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨a', ha, b', hb, rfl⟩ := h
    simp only [Cases.pick]
    split
    · exact iha ha
    · exact ihb hb

theorem Cases.bind_eval {k : LVal → Option Cases} {c d : Cases} (h : c.bind k = some d) :
    ∃ e, k (c.pick α ρ) = some e ∧ d.pick α ρ = e.pick α ρ := by
  simp only [Cases.bind, Option.map_eq_some_iff] at h
  obtain ⟨c', hc, rfl⟩ := h
  obtain ⟨e, he, h'⟩ := Cases.each_eval (α := α) (ρ := ρ) hc
  exact ⟨e, he, (Cases.prune_pick (by simp)).trans h'⟩

theorem both_eval {a b : Option Cases} {k : LVal → LVal → Option Cases} {d : Cases} (h : both a b k = some d) :
    ∃ c c' e, a = some c ∧ b = some c' ∧ k (c.pick α ρ) (c'.pick α ρ) = some e ∧ d.pick α ρ = e.pick α ρ := by
  simp only [both, bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, rfl, h⟩ := h
  obtain ⟨e, hv, h2⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
  simp only [Option.bind_eq_some_iff] at hv
  obtain ⟨c', hb, hv⟩ := hv
  obtain ⟨e', hw, h4⟩ := Cases.bind_eval (α := α) (ρ := ρ) hv
  exact ⟨c, c', e', rfl, hb, hw, h2.trans h4⟩

theorem formula_eval {p : Option Form} {d : Cases} (h : formula p = some d) :
    ∃ q, p = some q ∧ d.pick α ρ = .bool q := by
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
    simp only [Form.eval, Cases.eval, Cases.pick, iha ha, ihb hb, List.all_cons]
    cases q.eval α ρ <;> simp

theorem Cases.form_eval {c : Cases} {p : Form} (h : c.form = some p) : p.eval α ρ = (c.eval α ρ).truth := by
  rw [Cases.under_eval h, Cases.eval, Cases.prune_pick (by simp), ← Cases.eval]
  simp

theorem sameColumns_eval : ∀ {cs ds : List Term} {p : Form}, sameColumns cs ds = some p →
    p.eval α ρ = decide (cs.map (fun c => (c.eval α ρ).toArr) = ds.map fun d => (d.eval α ρ).toArr)
  | [], _, _, h => by simp [sameColumns] at h
  | _ :: _, [], _, h => by simp [sameColumns] at h
  | [a], [b], _, h => by
    simp only [sameColumns, Option.some.injEq] at h
    subst h
    simp [Form.eval]
  | a :: a' :: as, b :: bs, _, h => by
    simp only [sameColumns, Option.map_eq_some_iff] at h
    obtain ⟨q, h, rfl⟩ := h
    rw [Form.eval, sameColumns_eval h]
    simp [Form.eval]
  | [a], b :: b' :: bs, _, h => by simp [sameColumns] at h

/-- For arrays of structs, this needs the columns of each to be those of an array. -/
theorem LVal.same_eval : ∀ {v w : LVal} {p : Form}, v.same w = some p → v.Good α ρ → w.Good α ρ →
    p.eval α ρ = decide (v.eval α ρ = w.eval α ρ) := by
  intro v
  induction v with
  | pair a b iha ihb =>
    intro w p h ev ew
    cases w <;> simp only [LVal.same, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    obtain ⟨p', ha, q', hb, rfl⟩ := h
    simp only [Form.eval, LVal.eval, iha ha ev.1 ew.1, ihb hb ev.2 ew.2, Val.pair.injEq, Bool.decide_and]
  | bool q =>
    intro w p h ev ew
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
    intro w p h ev ew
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
    intro w p h ev ew
    cases w with
    | arr u =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      simp only [Form.eval, LVal.eval, Val.arr.injEq]
    | _ => simp [LVal.same] at h
  | unit =>
    intro w p h ev ew
    cases w with
    | unit =>
      simp only [LVal.same, Option.some.injEq] at h
      subst h
      rfl
    | _ => simp [LVal.same] at h
  | inl a iha =>
    intro w p h ev ew
    cases w <;> simp only [LVal.same, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    case inl c => simp only [LVal.eval, iha h ev ew, Val.inl.injEq]
    case inr c => subst h; simp [Form.eval, LVal.eval]
    case sum q c d =>
      obtain ⟨p', ha, rfl⟩ := h
      by_cases hq : q.eval α ρ = true <;> simp only [LVal.Good, hq, ite_true, Bool.false_eq_true, ite_false] at ev ew
      · simp [Form.eval, LVal.eval, hq, iha ha ev ew]
      · simp [Form.eval, LVal.eval, hq]
  | inr b ihb =>
    intro w p h ev ew
    cases w <;> simp only [LVal.same, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    case inr d => simp only [LVal.eval, ihb h ev ew, Val.inr.injEq]
    case inl c => subst h; simp [Form.eval, LVal.eval]
    case sum q c d =>
      obtain ⟨p', hb, rfl⟩ := h
      by_cases hq : q.eval α ρ = true <;> simp only [LVal.Good, hq, ite_true, Bool.false_eq_true, ite_false] at ev ew
      · simp [Form.eval, LVal.eval, hq]
      · simp [Form.eval, LVal.eval, hq, ihb hb ev ew]
  | sum q a b iha ihb =>
    intro w p h ev ew
    cases w <;> simp only [LVal.same, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
    case inl c =>
      obtain ⟨p', ha, rfl⟩ := h
      by_cases hq : q.eval α ρ = true <;> simp only [LVal.Good, hq, ite_true, Bool.false_eq_true, ite_false] at ev ew
      · simp [Form.eval, LVal.eval, hq, iha ha ev ew]
      · simp [Form.eval, LVal.eval, hq]
    case inr d =>
      obtain ⟨p', hb, rfl⟩ := h
      by_cases hq : q.eval α ρ = true <;> simp only [LVal.Good, hq, ite_true, Bool.false_eq_true, ite_false] at ev ew
      · simp [Form.eval, LVal.eval, hq]
      · simp [Form.eval, LVal.eval, hq, ihb hb ev ew]
    case sum r c d =>
      obtain ⟨p', ha, q', hb, rfl⟩ := h
      by_cases hq : q.eval α ρ = true <;> by_cases hr : r.eval α ρ = true <;>
        simp only [LVal.Good, hq, hr, ite_true, Bool.false_eq_true, ite_false] at ev ew
      · simp [Form.eval, LVal.eval, hq, hr, iha ha ev ew]
      · simp [Form.eval, LVal.eval, hq, hr]
      · simp [Form.eval, LVal.eval, hq, hr]
      · simp [Form.eval, LVal.eval, hq, hr, ihb hb ev ew]
  | rows t cs =>
    intro w p h ev ew
    cases w with
    | rows u ds =>
      simp only [LVal.same, Option.ite_none_right_eq_some, Bool.and_eq_true] at h
      rw [sameColumns_eval h.2]
      obtain ⟨xs, hx, ex⟩ := ev
      obtain ⟨ys, hy, ey⟩ := ew
      simp only [LVal.eval, Val.rows.injEq, ex, ey, rowsOf_cols hx, rowsOf_cols hy, cols_inj h.1.1 hx hy]
    | _ => simp [LVal.same] at h

theorem LVal.ofTerms_eval : ∀ {t : Ty} {ts : List Term}, (LVal.ofTerms t ts).Good α ρ ∧
    (LVal.ofTerms t ts).eval α ρ = (Elem.ofInts t (ts.map fun s => (s.eval α ρ).toInt)).val := by
  intro t
  induction t with
  | int lo hi => intro ts; cases ts <;> exact ⟨trivial, rfl⟩
  | pair a b iha ihb =>
    intro ts
    simp only [LVal.ofTerms, LVal.Good, LVal.eval, iha, ihb, Elem.ofInts, Elem.val, List.map_take, List.map_drop, and_self]
  | sum a b iha ihb =>
    intro ts
    cases ts with
    | nil => exact ⟨trivial, rfl⟩
    | cons s ts =>
      simp only [LVal.ofTerms, LVal.Good, LVal.eval, iha, ihb, Elem.ofInts, List.map_cons, Form.eval, Cmp.eval, Term.eval,
        coreInt, List.map_take, List.map_drop]
      by_cases hs : (s.eval α ρ).toInt = 0 <;> simp [hs, Elem.val]
  | _ => intro ts; exact ⟨trivial, rfl⟩

/-- `v` stands for the value `w`. -/
def LVal.Is (α : Var → Troth.Val) (ρ : List Int) (v : LVal) (w : Val) : Prop := v.eval α ρ = w ∧ v.Good α ρ

/-- `K` describes the view `V`. -/
structure Scope.Models (K : Scope) (α : Var → Troth.Val) (ρ : List Int) (V : View) : Prop where
  vars : ∀ x (v : LVal), K.vars[x]? = some v → ∀ ρ, v.Is α ρ (V.vars.get x)
  old : ∀ x (v : LVal), K.old[x]? = some v → ∀ ρ, v.Is α ρ (V.old.get x)
  result : ∀ v : LVal, K.result = some v → ∀ ρ, v.Is α ρ V.result
  depth : V.bound.length = K.depth
  bound : ∃ ρ₀, ρ = V.bound ++ ρ₀
  args : ∀ i d (v : LVal), K.args[i]? = some (d, v) → d ≤ K.depth ∧ v.Is α (ρ.drop (K.depth - d)) (V.args.getD i .unit)

/-- Inside a `case`. -/
theorem Scope.Models.bind {K : Scope} {V : View} (M : K.Models α ρ V) {v : LVal} {w : Val} (h : v.Is α ρ w) :
    Scope.Models { K with args := (K.depth, v) :: K.args } α ρ { V with args := w :: V.args } := by
  refine ⟨M.vars, M.old, M.result, M.depth, M.bound, fun i d u hu => ?_⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    simpa using h
  | succ i => exact M.args i d u (by simpa using hu)

theorem Spec.lower_is : ∀ (s : Spec) {K : Scope} {ρ : List Int} {V : View} {c : Cases},
    s.lower K = some c → K.Models α ρ V → (c.pick α ρ).Is α ρ (s.eval V) := by
  intro s
  induction s with
  | unit | lit => intro K ρ V c h _; simp only [Spec.lower, Option.some.injEq] at h; subst h; exact ⟨rfl, trivial⟩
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
    obtain ⟨ρ₀, rfl⟩ := M.bound
    rw [← M.depth] at hi
    refine ⟨?_, trivial⟩
    simp only [Cases.pick, LVal.eval, Term.eval, Troth.Val.toInt, Spec.eval, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]
  | arg i =>
    intro K ρ V c h M
    simp only [Spec.lower, Option.map_eq_some_iff] at h
    obtain ⟨⟨d, v⟩, h, rfl⟩ := h
    obtain ⟨_, ha, he⟩ := M.args i d v h
    have hl : (ρ.take (K.depth - d)).length = K.depth - d := by
      obtain ⟨ρ₀, rfl⟩ := M.bound
      rw [List.length_take, List.length_append, M.depth]
      omega
    have := LVal.eval_shift (α := α) (ys := ρ.take (K.depth - d)) (zs := ρ.drop (K.depth - d)) v
    rw [hl, List.take_append_drop] at this
    exact ⟨this.1.trans ha, this.2.mpr he⟩
  | pair a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    simp only [Option.some.injEq] at h3
    subst h3
    obtain ⟨a1, a2⟩ := iha h1 M
    obtain ⟨b1, b2⟩ := ihb h2 M
    rw [e3, Spec.eval, ← a1, ← b1]
    exact ⟨rfl, a2, b2⟩
  | case a p q iha ihp ihq =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨e, h3, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    obtain ⟨a1, a2⟩ := iha h1 M
    rw [e3, Spec.eval, ← a1]
    generalize c1.pick α ρ = v at h3 a2
    split at h3 <;> try simp only [reduceCtorEq] at h3
    · exact ihp h3 (M.bind ⟨rfl, a2⟩)
    · exact ihq h3 (M.bind ⟨rfl, a2⟩)
    · next r v w =>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] at h3
      obtain ⟨left, h4, right, h5, rfl⟩ := h3
      simp only [LVal.Good] at a2
      simp only [Cases.pick, LVal.eval]
      by_cases hr : r.eval α ρ = true <;> simp only [hr, ite_true, Bool.false_eq_true, ite_false] at a2 ⊢
      · exact ihp h4 (M.bind ⟨rfl, a2⟩)
      · exact ihq h5 (M.bind ⟨rfl, a2⟩)
  | inl a iha | inr a iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨e, h3, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    simp only [Option.some.injEq] at h3
    subst h3
    obtain ⟨a1, a2⟩ := iha h1 M
    rw [e3, Spec.eval, ← a1]
    exact ⟨rfl, a2⟩
  | fst a iha | snd a iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨e, h3, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    obtain ⟨a1, a2⟩ := iha h1 M
    rw [e3, Spec.eval, ← a1]
    generalize c1.pick α ρ = v at h3 a2
    split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3
    subst h3
    first | exact ⟨rfl, a2.1⟩ | exact ⟨rfl, a2.2⟩
  | len a iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨e, h3, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    obtain ⟨a1, _⟩ := iha h1 M
    rw [e3, Spec.eval, ← a1]
    generalize c1.pick α ρ = v at h3
    split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3 <;> subst h3
    · exact ⟨rfl, trivial⟩
    · exact ⟨by simp [Cases.pick, LVal.eval, rowsOf_length, Term.eval], trivial⟩
  | bin op a b iha ihb | idx a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    rw [e3, Spec.eval, ← (iha h1 M).1, ← (ihb h2 M).1]
    generalize c1.pick α ρ = v at h3
    generalize c2.pick α ρ = w at h3
    split at h3 <;> simp only [Option.some.injEq, reduceCtorEq] at h3
    subst h3
    exact ⟨rfl, trivial⟩
  | row t a i iha ihi =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    obtain ⟨a1, a2⟩ := iha h1 M
    rw [e3, Spec.eval, ← a1, ← (ihi h2 M).1]
    generalize c1.pick α ρ = v at h3 a2
    generalize c2.pick α ρ = w at h3
    split at h3 <;> simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq, reduceCtorEq] at h3
    obtain ⟨⟨hl, hf⟩, rfl⟩ := h3
    refine ⟨?_, LVal.ofTerms_eval.1⟩
    simp only [Cases.pick, LVal.ofTerms_eval, LVal.eval, Val.toRows, toInt_int]
    obtain ⟨xs, hx, ex⟩ := a2
    have := congrArg (List.map (getI · (Term.eval α ρ ‹Term›).toInt)) ex
    simp only [List.map_map, Function.comp_def] at this
    rw [ex, rowsOf_cols hx, cols_row hl hf hx.1, ← this]
    simp only [List.map_map, Function.comp_def, Term.eval, coreInt]
  | perm a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    obtain ⟨a1, a2⟩ := iha h1 M
    obtain ⟨b1, b2⟩ := ihb h2 M
    rw [e3, Spec.eval, ← a1, ← b1]
    generalize c1.pick α ρ = v at h3 a2
    generalize c2.pick α ρ = w at h3 b2
    split at h3 <;> try simp only [reduceCtorEq] at h3
    · obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
      simp only [Option.some.injEq] at h4
      subst h4
      rw [e4]
      exact ⟨congrArg ofBool (decide_eq_decide.mpr columnRows_one), trivial⟩
    · obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
      simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h4
      obtain ⟨hl, rfl⟩ := h4
      rw [e4]
      obtain ⟨xs, hx, ex⟩ := a2
      obtain ⟨ys, hy, ey⟩ := b2
      simp only [LVal.eval, ex, ey, rowsOf_cols hx, rowsOf_cols hy]
      exact ⟨congrArg ofBool (decide_eq_decide.mpr (by rw [ex, ey]; exact cols_perm hl hx hy)), trivial⟩
  | cmp op a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    rw [e3, Spec.eval, ← (iha h1 M).1, ← (ihb h2 M).1]
    generalize c1.pick α ρ = v at h3
    generalize c2.pick α ρ = w at h3
    split at h3 <;> try simp only [reduceCtorEq] at h3
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    simp only [Option.some.injEq] at h4
    subst h4
    rw [e4]
    exact ⟨rfl, trivial⟩
  | same a b iha ihb =>
    intro K ρ V c h M
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    obtain ⟨a1, a2⟩ := iha h1 M
    obtain ⟨b1, b2⟩ := ihb h2 M
    rw [e3, e4, Spec.eval, ← a1, ← b1]
    exact ⟨by rw [LVal.eval, LVal.same_eval h4 a2 b2], trivial⟩
  | not p ih =>
    intro K ρ V c h M
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨c1, h1, q', h2, rfl⟩ := h4
    rw [e4, Spec.eval, ← (ih h1 M).1]
    exact ⟨by simp only [LVal.eval, Form.eval, Cases.form_eval h2, Cases.eval], trivial⟩
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro K ρ V c h M
    obtain ⟨r, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq] at h4
    obtain ⟨c1, h1, q', h2, c2, h3, r', h5, rfl⟩ := h4
    rw [e4, Spec.eval, ← (ihp h1 M).1, ← (ihq h3 M).1]
    exact ⟨by simp only [LVal.eval, Form.eval, Cases.form_eval h2, Cases.form_eval h5, Cases.eval], trivial⟩
  | ite p a b ihp iha ihb =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨c1, h1, p', h2, a', ha, b', hb, rfl⟩ := h
    simp only [Cases.pick, Spec.eval, Cases.form_eval h2, Cases.eval, (ihp h1 M).1]
    split
    · exact iha ha M
    · exact ihb hb M
  | all lo hi p ihl ihh ihp =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨cp, hp, body, hb, h⟩ := h
    obtain ⟨c1, c2, e, h1, h2, h3, e3⟩ := both_eval (α := α) (ρ := ρ) h
    rw [e3, Spec.eval, ← (ihl h1 M).1, ← (ihh h2 M).1]
    generalize c1.pick α ρ = v at h3
    generalize c2.pick α ρ = w at h3
    split at h3 <;> try simp only [reduceCtorEq] at h3
    obtain ⟨q, h4, e4⟩ := formula_eval (α := α) (ρ := ρ) h3
    simp only [Option.some.injEq] at h4
    subst h4
    rw [e4]
    refine ⟨?_, trivial⟩
    simp only [Form.eval, LVal.eval, toInt_int]
    congr 2
    funext k
    rw [Cases.form_eval hb, Cases.eval]
    refine congrArg Val.truth (ihp hp ?_).1
    obtain ⟨ρ₀, rfl⟩ := M.bound
    refine ⟨M.vars, M.old, M.result, by simp [M.depth], ⟨ρ₀, rfl⟩, fun i d v hv => ?_⟩
    obtain ⟨h5, h6⟩ := M.args i d v hv
    refine ⟨Nat.le_succ_of_le h5, ?_⟩
    rw [Nat.succ_sub h5]
    exact h6
  | app f a ihf iha =>
    intro K ρ V c h M
    simp only [Spec.lower, bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h⟩ := h
    obtain ⟨e, h3, e3⟩ := Cases.bind_eval (α := α) (ρ := ρ) h
    rw [e3, Spec.eval]
    refine ihf h3 ⟨by simp, by simp, by simp, rfl, ⟨ρ, rfl⟩, fun i d u hu => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hu
      obtain ⟨rfl, rfl⟩ := hu
      exact ⟨Nat.le_refl _, by simpa using iha h1 M⟩
    | succ i => simp at hu

theorem Spec.form_eval {s : Spec} {K : Scope} {V : View} {p : Form} (h : s.form K = some p) (M : K.Models α [] V) :
    p.eval α [] = true ↔ s.holds V := by
  simp only [Spec.form, bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, h1, h2⟩ := h
  rw [Cases.form_eval h2, Cases.eval, (Spec.lower_is s h1 M).1, Spec.holds]

end Src
end Troth
