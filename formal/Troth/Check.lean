import Troth.SymExec

/-!
# Troth Core: certificates and their checker

A certificate refutes a context, which is a list of formulas. `Cert.check` is the only judge of
proofs in the system. `Cert.check_sound` says that a refuted context can't hold. The format is
described in `docs/specification/CORE.md`.
-/

namespace Troth

/-! ## Linear arithmetic -/

/-- `const + Σ coefficient * atom`. -/
structure Lin where
  const : Int
  terms : List (Int × Term)
  deriving Repr, Inhabited

def Lin.eval (α : Var → Val) (e : Lin) : Int :=
  e.const + (e.terms.map fun d => d.1 * (d.2.eval α []).toInt).sum

def addTerm (c : Int) (t : Term) : List (Int × Term) → List (Int × Term)
  | [] => if c = 0 then [] else [(c, t)]
  | (d, u) :: r => if t = u then (if d + c = 0 then r else (d + c, u) :: r) else (d, u) :: addTerm c t r

/-- `a + k * b` -/
def Lin.addMul (a : Lin) (k : Int) (b : Lin) : Lin :=
  ⟨a.const + k * b.const, b.terms.foldr (fun d r => addTerm (k * d.1) d.2 r) a.terms⟩

def Lin.isConst (a : Lin) : Bool := a.terms.isEmpty

/-- The array under a chain of updates, which has the same length. -/
def Term.base : Term → Term
  | .upd a _ _ => a.base
  | t => t

def Term.lin : Term → Lin
  | .lit n => ⟨n, []⟩
  | .bin .add a b => a.lin.addMul 1 b.lin
  | .bin .sub a b => a.lin.addMul (-1) b.lin
  | .bin .mul a b =>
    let ea := a.lin
    let eb := b.lin
    if ea.isConst then (⟨0, []⟩ : Lin).addMul ea.const eb
    else if eb.isConst then (⟨0, []⟩ : Lin).addMul eb.const ea
    else ⟨0, [(1, .bin .mul a b)]⟩
  | .len a => ⟨0, [(1, .len a.base)]⟩
  | t => ⟨0, [(1, t)]⟩

/-- `(e, true)` stands for `e = 0` and `(e, false)` for `e ≥ 0`. -/
def Form.constraint : Form → Option (Lin × Bool)
  | .cmp .le a b => some (b.lin.addMul (-1) a.lin, false)
  | .cmp .lt a b => some ((b.lin.addMul (-1) a.lin).addMul 1 ⟨-1, []⟩, false)
  | .cmp .eq a b => some (b.lin.addMul (-1) a.lin, true)
  | .not (.cmp .le a b) => some ((a.lin.addMul (-1) b.lin).addMul 1 ⟨-1, []⟩, false)
  | .not (.cmp .lt a b) => some (a.lin.addMul (-1) b.lin, false)
  | .lit false | .not (.lit true) => some (⟨-1, []⟩, false)
  | _ => none

def combine (Γ : List Form) : List (Nat × Int) → Option Lin
  | [] => some ⟨0, []⟩
  | (i, k) :: cs =>
    match (Γ[i]?).bind Form.constraint, combine Γ cs with
    | some (e, isEq), some acc => if isEq || decide (0 ≤ k) then some (acc.addMul k e) else none
    | _, _ => none

/-! ## Certificates -/

inductive Lemma where
  | selUpd (a i v j : Term)
  | div (a : Term) (d : Int)
  | congSel (a i j : Term)
  | congArr (a b i : Term)
  | mulMono (a b c : Term)
  | aeqRefl (a : Term)
  deriving Repr, Inhabited

def Lemma.form : Lemma → Option Form
  | .selUpd a i v j =>
    some (.and
      (.imp (.and (.cmp .eq i j) (.and (.cmp .le (.lit 0) i) (.cmp .lt i (.len a))))
        (.cmp .eq (.sel (.upd a i v) j) v))
      (.imp (.not (.cmp .eq i j)) (.cmp .eq (.sel (.upd a i v) j) (.sel a j))))
  | .div a d =>
    if 0 < d then
      let q := Term.bin .div a (.lit d)
      let r := Term.bin .mod a (.lit d)
      some (.and (.cmp .eq a (.bin .add (.bin .mul (.lit d) q) r))
        (.and (.imp (.cmp .le (.lit 0) a) (.and (.cmp .le (.lit 0) r) (.cmp .lt r (.lit d))))
          (.imp (.cmp .lt a (.lit 0))
            (.and (.cmp .lt (.bin .sub (.lit 0) (.lit d)) r) (.cmp .le r (.lit 0))))))
    else none
  | .congSel a i j => some (.imp (.cmp .eq i j) (.cmp .eq (.sel a i) (.sel a j)))
  | .congArr a b i =>
    some (.imp (.aeq a b) (.and (.cmp .eq (.sel a i) (.sel b i)) (.cmp .eq (.len a) (.len b))))
  | .mulMono a b c =>
    some (.imp (.and (.cmp .le a b) (.cmp .le (.lit 0) c)) (.cmp .le (.bin .mul a c) (.bin .mul b c)))
  | .aeqRefl a => some (.aeq a a)

inductive Cert where
  | lin (cs : List (Nat × Int))
  | contra (i j : Nat)
  | expand (i : Nat) (c : Cert)
  | cases (i : Nat) (c d : Cert)
  | split (p : Form) (c d : Cert)
  | inst (i : Nat) (t : Term) (c : Cert)
  | skolem (i : Nat) (c : Cert)
  | elem (i : Nat) (t : Term) (c : Cert)
  | lem (l : Lemma) (c : Cert)
  deriving Repr, Inhabited

/-- Consequences of a formula. -/
def Form.parts : Form → List Form
  | .and p q => [p, q]
  | .not (.or p q) => [.not p, .not q]
  | .not (.imp p q) => [p, .not q]
  | .not (.not p) => [p]
  | .hasTy t (.int lo hi) => [.cmp .le (.lit lo) t, .cmp .le t (.lit hi)]
  | .hasTy a (.arr _ _) => [.cmp .le (.lit 0) (.len a), .cmp .le (.len a) (.lit maxLen)]
  | _ => []

/-- One of the two holds if the formula does. -/
def Form.disj : Form → Option (Form × Form)
  | .or p q => some (p, q)
  | .imp p q => some (.not p, q)
  | .not (.and p q) => some (.not p, .not q)
  | .not (.cmp .eq a b) => some (.cmp .lt a b, .cmp .lt b a)
  | _ => none

/-- Replace `bvar d` by `t`, which has no bound variables. -/
def Term.inst (t : Term) (d : Nat) : Term → Term
  | .lit n => .lit n
  | .var x => .var x
  | .bvar i => if i = d then t else .bvar i
  | .bin op a b => .bin op (a.inst t d) (b.inst t d)
  | .len a => .len (a.inst t d)
  | .sel a i => .sel (a.inst t d) (i.inst t d)
  | .upd a i v => .upd (a.inst t d) (i.inst t d) (v.inst t d)

def Form.inst (t : Term) (d : Nat) : Form → Form
  | .lit b => .lit b
  | .cmp c a b => .cmp c (a.inst t d) (b.inst t d)
  | .aeq a b => .aeq (a.inst t d) (b.inst t d)
  | .hasTy u ty => .hasTy (u.inst t d) ty
  | .not p => .not (p.inst t d)
  | .and p q => .and (p.inst t d) (q.inst t d)
  | .or p q => .or (p.inst t d) (q.inst t d)
  | .imp p q => .imp (p.inst t d) (q.inst t d)
  | .all lo hi p => .all (lo.inst t d) (hi.inst t d) (p.inst t (d + 1))

def Cert.check : Cert → List Form → Bool
  | .lin cs, Γ =>
    match combine Γ cs with
    | some e => e.isConst && decide (e.const < 0)
    | none => false
  | .contra i j, Γ =>
    match Γ[i]?, Γ[j]? with
    | some (.not p), some q => decide (p = q)
    | _, _ => false
  | .expand i c, Γ =>
    match Γ[i]? with
    | some p => c.check (Γ ++ p.parts)
    | none => false
  | .cases i c d, Γ =>
    match (Γ[i]?).bind Form.disj with
    | some (p, q) => c.check (Γ ++ [p]) && d.check (Γ ++ [q])
    | none => false
  | .split p c d, Γ => c.check (Γ ++ [p]) && d.check (Γ ++ [.not p])
  | .inst i t c, Γ =>
    match Γ[i]? with
    | some (.all lo hi p) =>
      t.closed 0 && p.closed 1 &&
        c.check (Γ ++ [.imp (.and (.cmp .le lo t) (.cmp .lt t hi)) (p.inst t 0)])
    | _ => false
  | .skolem i c, Γ =>
    match Γ[i]? with
    | some (.not (.all lo hi p)) =>
      let y := Term.var (boundAll Γ)
      p.closed 1 &&
        c.check (Γ ++ [.cmp .le lo y, .cmp .lt y hi, .not (p.inst y 0)])
    | _ => false
  | .elem i t c, Γ =>
    match Γ[i]? with
    | some (.hasTy a (.arr lo hi)) =>
      c.check (Γ ++ [.imp (.and (.cmp .le (.lit 0) t) (.cmp .lt t (.len a)))
        (.and (.cmp .le (.lit lo) (.sel a t)) (.cmp .le (.sel a t) (.lit hi)))])
    | _ => false
  | .lem l c, Γ =>
    match l.form with
    | some p => c.check (Γ ++ [p])
    | none => false

/-! ## Soundness of linear arithmetic -/

theorem addTerm_eval {α : Var → Val} (c : Int) (t : Term) : ∀ r : List (Int × Term),
    ((addTerm c t r).map fun d => d.1 * (d.2.eval α []).toInt).sum =
      c * (t.eval α []).toInt + (r.map fun d => d.1 * (d.2.eval α []).toInt).sum
  | [] => by
    simp only [addTerm]
    split
    · next h => simp [h]
    · simp
  | (d, u) :: r => by
    simp only [addTerm]
    split
    · next h =>
      subst h
      split
      · next h0 =>
        have : d = -c := by omega
        subst this
        simp only [List.map_cons, List.sum_cons, Int.neg_mul]
        omega
      · simp only [List.map_cons, List.sum_cons, Int.add_mul]
        omega
    · simp only [List.map_cons, List.sum_cons, addTerm_eval c t r]
      omega

theorem Lin.addMul_eval {α : Var → Val} (a : Lin) (k : Int) (b : Lin) :
    (a.addMul k b).eval α = a.eval α + k * b.eval α := by
  have key : ∀ (ts r : List (Int × Term)),
      ((ts.foldr (fun d r => addTerm (k * d.1) d.2 r) r).map
        fun d => d.1 * (d.2.eval α []).toInt).sum =
      (r.map fun d => d.1 * (d.2.eval α []).toInt).sum +
        k * (ts.map fun d => d.1 * (d.2.eval α []).toInt).sum := by
    intro ts r
    induction ts with
    | nil => simp
    | cons d ts ih =>
      simp only [List.foldr_cons, addTerm_eval, ih, List.map_cons, List.sum_cons, Int.mul_add,
        Int.mul_assoc]
      omega
  simp only [Lin.eval, Lin.addMul, key, Int.mul_add]
  omega

theorem Lin.eval_const {α : Var → Val} {a : Lin} (h : a.isConst = true) : a.eval α = a.const := by
  simp only [Lin.isConst, List.isEmpty_iff] at h
  simp [Lin.eval, h]

theorem Term.base_length {α : Var → Val} : ∀ t : Term,
    (t.base.eval α []).toArr.length = (t.eval α []).toArr.length
  | .upd a i v => by
    simp only [Term.base, base_length a, Term.eval, Val.toArr, setI_length]
  | .lit _ | .var _ | .bvar _ | .bin _ _ _ | .len _ | .sel _ _ => rfl

theorem Term.lin_eval {α : Var → Val} : ∀ t : Term, t.lin.eval α = (t.eval α []).toInt := by
  have atom : ∀ t : Term, (⟨0, [(1, t)]⟩ : Lin).eval α = (t.eval α []).toInt := by
    intro t; simp [Lin.eval]
  intro t
  induction t with
  | lit n => simp [Term.lin, Lin.eval, Term.eval, Val.toInt]
  | bin op a b iha ihb =>
    cases op with
    | add => simp [Term.lin, Lin.addMul_eval, iha, ihb, Term.eval, Val.toInt, Op.eval]
    | sub =>
      simp only [Term.lin, Lin.addMul_eval, iha, ihb, Term.eval, Val.toInt, Op.eval]
      omega
    | mul =>
      simp only [Term.lin]
      split
      · next h =>
        rw [Lin.addMul_eval, ← Lin.eval_const (α := α) h, iha, ihb]
        simp [Lin.eval, Term.eval, Val.toInt, Op.eval]
      · split
        · next h =>
          rw [Lin.addMul_eval, ← Lin.eval_const (α := α) h, iha, ihb]
          simp [Lin.eval, Term.eval, Val.toInt, Op.eval, Int.mul_comm]
        · exact atom _
    | div => exact atom _
    | mod => exact atom _
  | len a =>
    simp only [Term.lin]
    rw [atom]
    simp only [Term.eval, Val.toInt, Term.base_length]
  | _ => exact atom _

/-- What a constraint says. -/
def Lin.meets (α : Var → Val) (e : Lin) (isEq : Bool) : Prop :=
  if isEq then e.eval α = 0 else 0 ≤ e.eval α

theorem Form.constraint_sound {α : Var → Val} {p : Form} {e : Lin} {isEq : Bool}
    (h : p.constraint = some (e, isEq)) (hp : p.eval α [] = true) : e.meets α isEq := by
  unfold Form.constraint at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals simp only [Form.eval, Cmp.eval, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.false_eq_true, Bool.not_true] at hp
  all_goals
    simp only [Lin.meets, Lin.addMul_eval, Term.lin_eval, ite_true, ite_false, Bool.false_eq_true]
    simp only [Lin.eval, List.map_nil, List.sum_nil]
    omega

theorem combine_sound {α : Var → Val} {Γ : List Form} (hΓ : holdAll α Γ) :
    ∀ {cs : List (Nat × Int)} {e : Lin}, combine Γ cs = some e → 0 ≤ e.eval α
  | [], e, h => by simp only [combine, Option.some.injEq] at h; subst h; simp [Lin.eval]
  | (i, k) :: cs, e, h => by
    simp only [combine] at h
    split at h
    · next f isEq acc h1 h2 =>
      split at h
      · next hk =>
        simp only [Option.some.injEq] at h
        subst h
        have ih := combine_sound hΓ h2
        simp only [Option.bind_eq_some_iff] at h1
        obtain ⟨p, hp, hc⟩ := h1
        have hm := Form.constraint_sound hc (hΓ p (List.mem_of_getElem? hp))
        rw [Lin.addMul_eval]
        cases isEq with
        | true =>
          simp only [Lin.meets, ite_true] at hm
          simp [hm, ih]
        | false =>
          simp only [Lin.meets, Bool.false_eq_true, ite_false] at hm
          simp only [Bool.false_or, decide_eq_true_eq] at hk
          have := Int.mul_nonneg hk hm
          omega
      · simp at h
    · simp at h

/-! ## Soundness of the other rules -/

theorem Form.parts_sound {α : Var → Val} {p : Form} (hp : p.eval α [] = true) :
    holdAll α p.parts := by
  unfold Form.parts
  split <;> simp_all [holdAll, Form.eval]
  · next t lo hi =>
    obtain ⟨n, hn, hr⟩ := Val.int_of_hasTy hp
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hr
    simp [Cmp.eval, Term.eval, hn, Val.toInt, hr]
  · next a lo hi =>
    obtain ⟨xs, hx, hl, _⟩ := Val.arr_of_hasTy hp
    simp only [Cmp.eval, Term.eval, hx, Val.toInt, Val.toArr, decide_eq_true_eq]
    omega

theorem Form.disj_sound {α : Var → Val} {p q r : Form} (h : p.disj = some (q, r))
    (hp : p.eval α [] = true) : q.eval α [] = true ∨ r.eval α [] = true := by
  unfold Form.disj at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  · simpa [Form.eval] using hp
  · simpa [Form.eval] using hp
  · simp only [Form.eval, Bool.not_eq_true', Bool.and_eq_false_iff] at hp ⊢
    exact hp
  · simp only [Form.eval, Cmp.eval, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at hp ⊢
    omega

theorem Term.inst_eval {α : Var → Val} {t : Term} (ht : t.closed 0 = true) {n : Int}
    (hn : t.eval α [] = .int n) : ∀ (u : Term) (ρ : List Int), u.closed (ρ.length + 1) = true →
      (u.inst t ρ.length).eval α ρ = u.eval α (ρ ++ [n]) := by
  intro u
  induction u with
  | lit | var => intros; rfl
  | bvar i =>
    intro ρ hc
    simp only [Term.closed, decide_eq_true_eq] at hc
    simp only [Term.inst]
    split
    · next h => subst h; rw [Term.eval_closed ht, hn]; simp [Term.eval, List.getD_eq_getElem?_getD]
    · next h =>
      have : i < ρ.length := by omega
      simp [Term.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  | bin op a b iha ihb =>
    intro ρ hc
    simp only [Term.closed, Bool.and_eq_true] at hc
    simp only [Term.inst, Term.eval, iha ρ hc.1, ihb ρ hc.2]
  | len a iha => intro ρ hc; simp only [Term.inst, Term.eval, iha ρ hc]
  | sel a i iha ihi =>
    intro ρ hc
    simp only [Term.closed, Bool.and_eq_true] at hc
    simp only [Term.inst, Term.eval, iha ρ hc.1, ihi ρ hc.2]
  | upd a i v iha ihi ihv =>
    intro ρ hc
    simp only [Term.closed, Bool.and_eq_true] at hc
    simp only [Term.inst, Term.eval, iha ρ hc.1.1, ihi ρ hc.1.2, ihv ρ hc.2]

theorem Form.inst_eval {α : Var → Val} {t : Term} (ht : t.closed 0 = true) {n : Int}
    (hn : t.eval α [] = .int n) : ∀ (p : Form) (ρ : List Int), p.closed (ρ.length + 1) = true →
      (p.inst t ρ.length).eval α ρ = p.eval α (ρ ++ [n]) := by
  have hT := Term.inst_eval (α := α) ht hn
  intro p
  induction p with
  | lit => intros; rfl
  | cmp c a b | aeq a b =>
    intro ρ hc
    simp only [Form.closed, Bool.and_eq_true] at hc
    simp only [Form.inst, Form.eval, hT _ ρ hc.1, hT _ ρ hc.2]
  | hasTy u ty => intro ρ hc; simp only [Form.inst, Form.eval, hT _ ρ hc]
  | not p ih => intro ρ hc; simp only [Form.inst, Form.eval, ih ρ hc]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro ρ hc
    simp only [Form.closed, Bool.and_eq_true] at hc
    simp only [Form.inst, Form.eval, ihp ρ hc.1, ihq ρ hc.2]
  | all lo hi p ih =>
    intro ρ hc
    simp only [Form.closed, Bool.and_eq_true] at hc
    simp only [Form.inst, Form.eval, hT _ ρ hc.1.1, hT _ ρ hc.1.2]
    congr 1
    funext k
    exact ih (k :: ρ) hc.2

/-- As `inst_eval`, for terms that may denote arrays: a bound variable only matters through its
integer value, and `toInt` of an array is 0. -/
theorem allInRange_iff {lo hi : Int} {f : Int → Bool} :
    allInRange lo hi f = true ↔ ∀ k, lo ≤ k → k < hi → f k = true := by
  simp only [allInRange, List.all_eq_true, List.mem_range]
  constructor
  · intro h k h1 h2
    have := h (k - lo).toNat (by omega)
    rwa [show lo + ((k - lo).toNat : Int) = k by omega] at this
  · intro h k hk
    exact h _ (by omega) (by omega)

theorem tmod_bounds {a d : Int} (hd : 0 < d) :
    a = d * Int.tdiv a d + Int.tmod a d ∧ (0 ≤ a → 0 ≤ Int.tmod a d ∧ Int.tmod a d < d) ∧
      (a < 0 → -d < Int.tmod a d ∧ Int.tmod a d ≤ 0) := by
  refine ⟨(Int.mul_tdiv_add_tmod a d).symm, fun h => ?_, fun h => ?_⟩
  · exact ⟨Int.tmod_nonneg d h, Int.tmod_lt_of_pos a hd⟩
  · have h1 := Int.tmod_nonneg d (a := -a) (by omega)
    have h2 := Int.tmod_lt_of_pos (-a) hd
    rw [Int.neg_tmod] at h1 h2
    omega

theorem getI_setI {xs : List Int} {i j v : Int} :
    getI (setI xs i v) j =
      if i = j ∧ 0 ≤ i ∧ i < xs.length then v else getI xs j := by
  unfold getI setI
  by_cases hj : j < 0
  · have : ¬ (i = j ∧ 0 ≤ i ∧ i < xs.length) := by omega
    simp [hj, this]
  · by_cases hi : i < 0
    · have : ¬ (i = j ∧ 0 ≤ i ∧ i < xs.length) := by omega
      simp [hi, this]
    · simp only [hi, hj, ite_false, List.getD_eq_getElem?_getD, List.getElem?_set]
      by_cases e : i = j
      · subst e
        by_cases hl : i < xs.length
        · have h1 : i.toNat < xs.length := by omega
          have h2 : 0 ≤ i := by omega
          simp [h1, h2, hl]
        · have h1 : ¬ i.toNat < xs.length := by omega
          have h2 : xs.length ≤ i.toNat := by omega
          simp [h1, hl, List.getElem?_eq_none h2]
      · have : i.toNat ≠ j.toNat := by omega
        simp [this, e]

theorem Lemma.form_sound {α : Var → Val} {l : Lemma} {p : Form} (h : l.form = some p) :
    p.eval α [] = true := by
  cases l with
  | selUpd a i v j =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval, Cmp.eval, Term.eval, Val.toInt, Val.toArr, getI_setI, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      decide_eq_true_eq, Bool.not_eq_false']
    refine ⟨?_, ?_⟩
    · split
      · exact .inr rfl
      · next h => left; omega
    · split
      · next h => exact .inl h.1
      · exact .inr rfl
  | div a d =>
    simp only [Lemma.form] at h
    split at h
    · next hd =>
      simp only [Option.some.injEq] at h
      subst h
      have := tmod_bounds (a := (a.eval α []).toInt) hd
      simp only [Form.eval, Cmp.eval, Term.eval, Val.toInt, Op.eval, Bool.and_eq_true,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      simp only [Val.toInt] at this
      omega
    · simp at h
  | congSel a i j =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval, Cmp.eval, Term.eval, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases e : (i.eval α []).toInt = (j.eval α []).toInt
    · right; rw [e]
    · exact .inl e
  | congArr a b i =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval, Cmp.eval, Term.eval, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases e : (a.eval α []).toArr = (b.eval α []).toArr
    · right; rw [e]; exact ⟨rfl, rfl⟩
    · exact .inl e
  | mulMono a b c =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval, Cmp.eval, Term.eval, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq, Op.eval]
    simp only [Val.toInt]
    by_cases h1 : (a.eval α []).toInt ≤ (b.eval α []).toInt
    · by_cases h2 : 0 ≤ (c.eval α []).toInt
      · exact .inr (Int.mul_le_mul_of_nonneg_right h1 h2)
      · exact .inl (.inr h2)
    · exact .inl (.inl h1)
  | aeqRefl a =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp [Form.eval]

end Troth
