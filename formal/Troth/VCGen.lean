import Troth.Hoare

/-!
# Troth Core: obligations by symbolic execution

`Fn.obs` walks a body and emits proof obligations. `Fn.obs_sound` says that if they are all
valid, the body meets its contract according to `wp`.
-/

namespace Troth

/-! ## Substitution -/

def Term.subst (δ : Var → Term) : Term → Term
  | .lit n => .lit n
  | .var x => δ x
  | .bvar i => .bvar i
  | .bin op a b => .bin op (a.subst δ) (b.subst δ)
  | .len a => .len (a.subst δ)
  | .sel a i => .sel (a.subst δ) (i.subst δ)
  | .upd a i v => .upd (a.subst δ) (i.subst δ) (v.subst δ)

def Form.subst (δ : Var → Term) : Form → Form
  | .lit b => .lit b
  | .cmp c a b => .cmp c (a.subst δ) (b.subst δ)
  | .aeq a b => .aeq (a.subst δ) (b.subst δ)
  | .perm as bs => .perm (as.map (·.subst δ)) (bs.map (·.subst δ))
  | .hasTy t ty => .hasTy (t.subst δ) ty
  | .not p => .not (p.subst δ)
  | .and p q => .and (p.subst δ) (q.subst δ)
  | .or p q => .or (p.subst δ) (q.subst δ)
  | .imp p q => .imp (p.subst δ) (q.subst δ)
  | .all lo hi p => .all (lo.subst δ) (hi.subst δ) (p.subst δ)

theorem Term.eval_closed {α : Var → Val} : ∀ {t : Term} {ρ : List Int},
    t.closed 0 = true → t.eval α ρ = t.eval α []
  | .lit _, _, _ => rfl
  | .var _, _, _ => rfl
  | .bvar i, _, h => by simp [Term.closed] at h
  | .bin op a b, ρ, h => by
    simp only [Term.closed, Bool.and_eq_true] at h
    simp only [Term.eval, eval_closed (ρ := ρ) h.1, eval_closed (ρ := ρ) h.2]
  | .len a, ρ, h => by
    simp only [Term.closed] at h
    simp only [Term.eval, eval_closed (ρ := ρ) h]
  | .sel a i, ρ, h => by
    simp only [Term.closed, Bool.and_eq_true] at h
    simp only [Term.eval, eval_closed (ρ := ρ) h.1, eval_closed (ρ := ρ) h.2]
  | .upd a i v, ρ, h => by
    simp only [Term.closed, Bool.and_eq_true] at h
    simp only [Term.eval, eval_closed (ρ := ρ) h.1.1, eval_closed (ρ := ρ) h.1.2,
      eval_closed (ρ := ρ) h.2]

theorem Term.eval_subst {S : Var → Bool} {δ : Var → Term} {α β : Var → Val}
    (h : ∀ x, S x = true → (δ x).closed 0 = true ∧ β x = (δ x).eval α []) :
    ∀ (t : Term) (ρ : List Int), t.vars S = true → (t.subst δ).eval α ρ = t.eval β ρ := by
  intro t
  induction t with
  | lit | bvar => intros; rfl
  | var x =>
    intro ρ hx
    obtain ⟨h1, h2⟩ := h x hx
    simp only [Term.subst, Term.eval, h2, Term.eval_closed h1]
  | bin op a b iha ihb =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.subst, Term.eval, iha ρ hx.1, ihb ρ hx.2]
  | len a iha => intro ρ hx; simp only [Term.subst, Term.eval, iha ρ hx]
  | sel a i iha ihi =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.subst, Term.eval, iha ρ hx.1, ihi ρ hx.2]
  | upd a i v iha ihi ihv =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.subst, Term.eval, iha ρ hx.1.1, ihi ρ hx.1.2, ihv ρ hx.2]

theorem map_congr_all {β : Type} {f g : Term → β} {ts : List Term} {S : Term → Bool} (hs : ts.all S = true)
    (h : ∀ t, S t = true → f t = g t) : ts.map f = ts.map g :=
  List.map_congr_left fun t ht => h t (List.all_eq_true.mp hs t ht)

theorem Form.eval_subst {S : Var → Bool} {δ : Var → Term} {α β : Var → Val}
    (h : ∀ x, S x = true → (δ x).closed 0 = true ∧ β x = (δ x).eval α []) :
    ∀ (p : Form) (ρ : List Int), p.vars S = true → (p.subst δ).eval α ρ = p.eval β ρ := by
  have ht := Term.eval_subst h
  intro p
  induction p with
  | lit => intros; rfl
  | cmp c a b | aeq a b =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.subst, Form.eval, ht _ ρ hx.1, ht _ ρ hx.2]
  | perm as bs =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    have same := fun t h => congrArg Val.toArr (ht t ρ h)
    simp only [Form.subst, Form.eval, List.map_map, Function.comp_def, map_congr_all hx.1 same, map_congr_all hx.2 same]
  | hasTy t ty => intro ρ hx; simp only [Form.subst, Form.eval, ht _ ρ hx]
  | not p ih => intro ρ hx; simp only [Form.subst, Form.eval, ih ρ hx]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.subst, Form.eval, ihp ρ hx.1, ihq ρ hx.2]
  | all lo hi p ih =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.subst, Form.eval, ht _ ρ hx.1.1, ht _ ρ hx.1.2, ih _ hx.2]

/-- Evaluation only depends on the variables that occur. -/
theorem Term.eval_congr {S : Var → Bool} {α β : Var → Val} (h : ∀ x, S x = true → α x = β x) :
    ∀ (t : Term) (ρ : List Int), t.vars S = true → t.eval α ρ = t.eval β ρ := by
  intro t
  induction t with
  | lit | bvar => intros; rfl
  | var x => intro _ hx; exact h x hx
  | bin op a b iha ihb =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.eval, iha ρ hx.1, ihb ρ hx.2]
  | len a iha => intro ρ hx; simp only [Term.eval, iha ρ hx]
  | sel a i iha ihi =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.eval, iha ρ hx.1, ihi ρ hx.2]
  | upd a i v iha ihi ihv =>
    intro ρ hx
    simp only [Term.vars, Bool.and_eq_true] at hx
    simp only [Term.eval, iha ρ hx.1.1, ihi ρ hx.1.2, ihv ρ hx.2]

theorem Form.eval_congr {S : Var → Bool} {α β : Var → Val} (h : ∀ x, S x = true → α x = β x) :
    ∀ (p : Form) (ρ : List Int), p.vars S = true → p.eval α ρ = p.eval β ρ := by
  have ht := Term.eval_congr h
  intro p
  induction p with
  | lit => intros; rfl
  | cmp c a b | aeq a b =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.eval, ht _ ρ hx.1, ht _ ρ hx.2]
  | perm as bs =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    have same := fun t h => congrArg Val.toArr (ht t ρ h)
    simp only [Form.eval, map_congr_all hx.1 same, map_congr_all hx.2 same]
  | hasTy t ty => intro ρ hx; simp only [Form.eval, ht _ ρ hx]
  | not p ih => intro ρ hx; simp only [Form.eval, ih ρ hx]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.eval, ihp ρ hx.1, ihq ρ hx.2]
  | all lo hi p ih =>
    intro ρ hx
    simp only [Form.vars, Bool.and_eq_true] at hx
    simp only [Form.eval, ht _ ρ hx.1.1, ht _ ρ hx.1.2, ih _ hx.2]

/-! ## Fresh variables -/

/-- Above every variable that occurs. -/
def Term.bound : Term → Nat
  | .lit _ | .bvar _ => 0
  | .var x => x + 1
  | .bin _ a b => max a.bound b.bound
  | .len a => a.bound
  | .sel a i => max a.bound i.bound
  | .upd a i v => max (max a.bound i.bound) v.bound

def Term.bounds (ts : List Term) : Nat := ts.foldr (fun t n => max t.bound n) 0

def Form.bound : Form → Nat
  | .lit _ => 0
  | .cmp _ a b | .aeq a b => max a.bound b.bound
  | .perm as bs => max (Term.bounds as) (Term.bounds bs)
  | .hasTy t _ => t.bound
  | .not p => p.bound
  | .and p q | .or p q | .imp p q => max p.bound q.bound
  | .all lo hi p => max (max lo.bound hi.bound) p.bound

def below (n : Nat) (x : Var) : Bool := decide (x < n)

theorem Term.vars_of_bound {n : Nat} : ∀ (t : Term), t.bound ≤ n → t.vars (below n) = true := by
  intro t
  induction t <;> simp_all [Term.bound, Term.vars, Nat.max_le, below, Nat.succ_le_iff]

theorem Term.vars_of_bounds {n : Nat} : ∀ (ts : List Term), Term.bounds ts ≤ n → ts.all (·.vars (below n)) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [bounds, List.foldr_cons, Nat.max_le] at h
    rw [List.all_cons, vars_of_bound t h.1, vars_of_bounds ts h.2, Bool.and_self]

theorem Form.vars_of_bound {n : Nat} : ∀ (p : Form), p.bound ≤ n → p.vars (below n) = true := by
  intro p
  induction p <;> simp_all [Form.bound, Form.vars, Nat.max_le, Term.vars_of_bound, Term.vars_of_bounds, -List.all_eq_true]

def boundAll (Φ : List Form) : Nat := Φ.foldr (fun p n => max p.bound n) 0

theorem bound_le_boundAll {Φ : List Form} {p : Form} (h : p ∈ Φ) : p.bound ≤ boundAll Φ := by
  induction Φ with
  | nil => simp at h
  | cons q Φ ih =>
    simp only [boundAll, List.foldr_cons, List.mem_cons] at *
    rcases h with rfl | h
    · omega
    · have := ih h; omega

def put (α : Var → Val) (n : Var) (v : Val) : Var → Val := fun x => if x = n then v else α x

theorem Form.eval_upd {α : Var → Val} {n : Var} {v : Val} {p : Form} (h : p.bound ≤ n)
    (ρ : List Int) : p.eval (put α n v) ρ = p.eval α ρ := by
  refine Form.eval_congr (S := below n) ?_ p ρ (Form.vars_of_bound p h)
  intro x hx
  simp only [below, decide_eq_true_eq] at hx
  have : x ≠ n := Nat.ne_of_lt hx
  simp [put, this]

theorem Term.eval_upd {α : Var → Val} {n : Var} {v : Val} {t : Term} (h : t.bound ≤ n)
    (ρ : List Int) : t.eval (put α n v) ρ = t.eval α ρ := by
  refine Term.eval_congr (S := below n) ?_ t ρ (Term.vars_of_bound t h)
  intro x hx
  simp only [below, decide_eq_true_eq] at hx
  have : x ≠ n := Nat.ne_of_lt hx
  simp [put, this]

/-! ## Obligations and symbolic states -/

structure Ob where
  lbl : Nat
  kind : String
  /-- The values of variables that aren't what they were on entry. Only for messages. -/
  vars : List (Var × Term)
  hyps : List Form
  goal : Form
  deriving Repr, DecidableEq, Inhabited

def holdAll (α : Var → Val) (Φ : List Form) : Prop := ∀ p ∈ Φ, p.eval α [] = true

def Ob.valid (o : Ob) : Prop := ∀ α, holdAll α o.hyps → o.goal.eval α [] = true

def allValid (os : List Ob) : Prop := ∀ o ∈ os, o.valid

theorem allValid_append {xs ys : List Ob} : allValid (xs ++ ys) ↔ allValid xs ∧ allValid ys := by
  simp [allValid, or_imp, forall_and]

theorem holdAll_append {α : Var → Val} {xs ys : List Form} :
    holdAll α (xs ++ ys) ↔ holdAll α xs ∧ holdAll α ys := by
  simp [holdAll, or_imp, forall_and]

/-- `vars` maps a program variable to its current value. A variable that is not listed still has
its value on entry, which is the logical variable with the same number. `next` only grows, and new
logical variables are at least `next`. -/
structure Sym where
  vars : List (Var × Term)
  hyps : List Form
  next : Nat
  deriving Inhabited

def lookT : List (Var × Term) → Var → Term
  | [], x => .var x
  | (y, t) :: r, x => if x = y then t else lookT r x

def Sym.look (st : Sym) (x : Var) : Term := lookT st.vars x

def eraseT : List (Var × Term) → Var → List (Var × Term)
  | [], _ => []
  | (y, t) :: r, x => if x = y then eraseT r x else (y, t) :: eraseT r x

def Sym.set (st : Sym) (x : Var) (t : Term) : Sym := { st with vars := (x, t) :: eraseT st.vars x }

def Sym.assume (st : Sym) (Φ : List Form) : Sym := { st with hyps := st.hyps ++ Φ }

theorem lookT_erase {x y : Var} (h : y ≠ x) : ∀ m, lookT (eraseT m x) y = lookT m y
  | [] => rfl
  | (z, t) :: r => by
    simp only [eraseT]
    split
    · next e => subst e; simp only [lookT, h, ite_false, lookT_erase h r]
    · simp only [lookT, lookT_erase h r]

theorem Sym.look_set (st : Sym) (x y : Var) (t : Term) :
    (st.set x t).look y = if y = x then t else st.look y := by
  simp only [Sym.look, Sym.set, lookT]
  split
  · rfl
  · next h => exact lookT_erase h st.vars

def boundVars (m : List (Var × Term)) : Nat := m.foldr (fun d n => max d.2.bound n) 0

/-- `B` is above every variable of the function. -/
def Sym.fresh (B : Nat) (st : Sym) : Nat :=
  max (max B st.next) (max (boundVars st.vars) (boundAll st.hyps))

theorem lookT_bound {x : Nat} : ∀ m, (lookT m x).bound ≤ max (x + 1) (boundVars m)
  | [] => by simp only [lookT, Term.bound]; omega
  | (y, t) :: r => by
    have := lookT_bound (x := x) r
    simp only [lookT, boundVars, List.foldr_cons] at *
    split <;> omega

/-! ## Symbolic evaluation -/

def range (lo hi : Int) (t : Term) : Form := .and (.cmp .le (.lit lo) t) (.cmp .le t (.lit hi))

abbrev Conds := List (String × Form)

/-- The array under a chain of updates, which has the same length. -/
def Term.base : Term → Term
  | .upd a _ _ => a.base
  | t => t

theorem Term.base_length {α : Var → Val} : ∀ t : Term,
    (t.base.eval α []).toArr.length = (t.eval α []).toArr.length
  | .upd a i v => by
    simp only [Term.base, base_length a, Term.eval]
    exact (setI_length _ _ _).symm
  | .lit _ | .var _ | .bvar _ | .bin _ _ _ | .len _ | .sel _ _ => rfl

theorem Term.base_closed {n : Nat} : ∀ t : Term, t.closed n = true → t.base.closed n = true
  | .upd a i v, h => by
    simp only [Term.closed, Bool.and_eq_true] at h
    exact base_closed a h.1.1
  | .lit _, h | .var _, h | .bvar _, h | .bin _ _ _, h | .len _, h | .sel _ _, h => h

/-- The value of an expression, and what it takes not to fault, in order. A length is that of the array before any stores.
Otherwise the obligations of `n` stores in a row would repeat up to `n` of them, `n` times each. -/
def AExp.sym (δ : Var → Term) : AExp → Term × Conds
  | .lit n => (.lit n, [])
  | .var x => (δ x, [])
  | .bin op lo hi a b =>
    let ra := a.sym δ
    let rb := b.sym δ
    (.bin op ra.1 rb.1,
      ra.2 ++ rb.2 ++
        (if op.isDiv then
          [("div-zero", .not (.cmp .eq rb.1 (.lit 0))), ("overflow", range lo hi (.bin .div ra.1 rb.1))]
        else []) ++ [("overflow", range lo hi (.bin op ra.1 rb.1))])
  | .cast lo hi a =>
    let ra := a.sym δ
    (ra.1, ra.2 ++ [("overflow", range lo hi ra.1)])
  | .len a =>
    let ra := a.sym δ
    (.len ra.1.base, ra.2)
  | .idx a i =>
    let ra := a.sym δ
    let ri := i.sym δ
    (.sel ra.1 ri.1,
      ra.2 ++ ri.2 ++ [("bounds", .and (.cmp .le (.lit 0) ri.1) (.cmp .lt ri.1 (.len ra.1.base)))])

def BExp.sym (δ : Var → Term) : BExp → Form × Conds
  | .lit b => (.lit b, [])
  | .var x => (.not (.cmp .eq (δ x) (.lit 0)), [])
  | .cmp c a b =>
    let ra := a.sym δ
    let rb := b.sym δ
    (.cmp c ra.1 rb.1, ra.2 ++ rb.2)
  | .not a =>
    let ra := a.sym δ
    (.not ra.1, ra.2)
  | .and a b =>
    let ra := a.sym δ
    let rb := b.sym δ
    (.and ra.1 rb.1, ra.2 ++ rb.2.map fun c => (c.1, .imp ra.1 c.2))
  | .or a b =>
    let ra := a.sym δ
    let rb := b.sym δ
    (.or ra.1 rb.1, ra.2 ++ rb.2.map fun c => (c.1, .imp (.not ra.1) c.2))

def symArgs (δ : Var → Term) : List AExp → List Term × Conds
  | [] => ([], [])
  | e :: es =>
    let r := e.sym δ
    let rs := symArgs δ es
    (r.1 :: rs.1, r.2 ++ rs.2)

def condsHold (α : Var → Val) (cs : Conds) : Prop := ∀ c ∈ cs, c.2.eval α [] = true

theorem condsHold_append {α : Var → Val} {xs ys : Conds} :
    condsHold α (xs ++ ys) ↔ condsHold α xs ∧ condsHold α ys := by
  simp [condsHold, or_imp, forall_and]

theorem condsHold_map {α : Var → Val} {cs : Conds} : condsHold α cs ↔ holdAll α (cs.map (·.2)) := by
  simp only [condsHold, holdAll, List.mem_map]
  exact ⟨fun h p ⟨c, hc, e⟩ => e ▸ h c hc, fun h c hc => h _ ⟨c, hc, rfl⟩⟩

/-- `δ` describes the store `σ` for the variables of `Γ`. -/
def describes (Γ : TyEnv) (δ : Var → Term) (α : Var → Val) (σ : Store) : Prop :=
  ∀ x, Γ.has x = true → (δ x).closed 0 = true ∧ σ.get x = (δ x).eval α []

theorem range_eval {α : Var → Val} {lo hi : Int} {t : Term} :
    (range lo hi t).eval α [] = inRange lo hi (t.eval α []).toInt := by
  simp only [range, Form.eval, Cmp.eval, Term.eval, inRange]
  rfl

theorem AExp.sym_sound {Γ : TyEnv} {δ : Var → Term} {α : Var → Val} {σ : Store}
    (hd : describes Γ δ α σ) (hσ : σ.wt Γ) :
    ∀ (e : AExp) (t : Ty), e.ty Γ = some t → condsHold α (e.sym δ).2 →
      e.eval σ = .ok ((e.sym δ).1.eval α []) ∧ (e.sym δ).1.closed 0 = true := by
  intro e
  induction e with
  | lit n => intro t _ _; exact ⟨rfl, rfl⟩
  | var x =>
    intro t ht _
    simp only [AExp.ty] at ht
    obtain ⟨h1, h2⟩ := hd x (by simp [TyEnv.has, ht])
    exact ⟨by simp [AExp.eval, AExp.sym, h2], h1⟩
  | bin op lo hi a b iha ihb =>
    intro t ht hc
    simp only [AExp.ty] at ht
    split at ht
    · next la ha lb hb h1 h2 =>
      simp only [AExp.sym, condsHold_append] at hc
      obtain ⟨⟨⟨ca, cb⟩, cdiv⟩, cr⟩ := hc
      obtain ⟨ea, ka⟩ := iha _ h1 ca
      obtain ⟨eb, kb⟩ := ihb _ h2 cb
      have ta := AExp.eval_typed hσ a _ h1
      have tb := AExp.eval_typed hσ b _ h2
      rw [ea] at ta
      rw [eb] at tb
      obtain ⟨m, hm⟩ : ∃ m, ((a.sym δ).1.eval α []) = .int m := by
        rcases ta with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
        · cases hv; obtain ⟨n, hn, _⟩ := Val.int_of_hasTy tv; exact ⟨n, hn⟩
        · cases hf
      obtain ⟨n, hn⟩ : ∃ n, ((b.sym δ).1.eval α []) = .int n := by
        rcases tb with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
        · cases hv; obtain ⟨n, hn, _⟩ := Val.int_of_hasTy tv; exact ⟨n, hn⟩
        · cases hf
      have hr : inRange lo hi (op.eval m n) = true := by
        have := cr _ (List.mem_singleton.mpr rfl)
        simpa [range_eval, Term.eval, hm, hn, Val.toInt] using this
      refine ⟨?_, by simp [AExp.sym, Term.closed, ka, kb]⟩
      simp only [AExp.eval, ea, eb, hm, hn, Res.int, bind, Except.bind, AExp.sym, Term.eval,
        Val.toInt, hr, ite_true]
      cases hop : op.isDiv with
      | false => simp
      | true =>
        simp only [hop, ite_true] at cdiv
        have h0 := cdiv _ (List.mem_cons_self ..)
        have hq := cdiv _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
        simp only [range_eval, Term.eval, hm, hn, Val.toInt, Op.eval] at hq
        simp only [Form.eval, Cmp.eval, Term.eval, hn, Val.toInt, Bool.not_eq_true',
          decide_eq_false_iff_not] at h0
        simp [h0, hq]
    · simp at ht
  | cast lo hi a iha =>
    intro t ht hc
    simp only [AExp.ty] at ht
    split at ht
    · next la ha h1 =>
      simp only [AExp.sym, condsHold_append] at hc
      obtain ⟨ea, ka⟩ := iha _ h1 hc.1
      have ta := AExp.eval_typed hσ a _ h1
      rw [ea] at ta
      rcases ta with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
      · cases hv
        obtain ⟨n, hn, _⟩ := Val.int_of_hasTy tv
        have hr := hc.2 _ (List.mem_singleton.mpr rfl)
        simp only [range_eval, hn, Val.toInt] at hr
        exact ⟨by simp [AExp.eval, AExp.sym, ea, hn, Res.int, bind, Except.bind, hr], ka⟩
      · cases hf
    · simp at ht
  | len a iha =>
    intro t ht hc
    simp only [AExp.ty] at ht
    split at ht
    · next lo hi h1 =>
      obtain ⟨ea, ka⟩ := iha _ h1 hc
      have ta := AExp.eval_typed hσ a _ h1
      rw [ea] at ta
      rcases ta with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
      · cases hv
        obtain ⟨xs, hn, _⟩ := Val.arr_of_hasTy tv
        refine ⟨?_, Term.base_closed _ ka⟩
        simp only [AExp.sym, Term.eval, Term.base_length]
        simp [AExp.eval, ea, hn, Res.arr, bind, Except.bind, Val.toArr]
      · cases hf
    · simp at ht
  | idx a i iha ihi =>
    intro t ht hc
    simp only [AExp.ty] at ht
    split at ht
    · next lo hi li hi' h1 h2 =>
      simp only [AExp.sym, condsHold_append] at hc
      obtain ⟨⟨ca, ci⟩, cb⟩ := hc
      obtain ⟨ea, ka⟩ := iha _ h1 ca
      obtain ⟨ei, ki⟩ := ihi _ h2 ci
      have ta := AExp.eval_typed hσ a _ h1
      have ti := AExp.eval_typed hσ i _ h2
      rw [ea] at ta
      rw [ei] at ti
      rcases ta with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
      · cases hv
        obtain ⟨xs, hx, _⟩ := Val.arr_of_hasTy tv
        rcases ti with ⟨w, hw, tw⟩ | ⟨f, hf, _⟩
        · cases hw
          obtain ⟨n, hn, _⟩ := Val.int_of_hasTy tw
          have hb := cb _ (List.mem_singleton.mpr rfl)
          simp only [Form.eval, Cmp.eval, Term.eval, Term.base_length] at hb
          simp only [hx, hn, Val.toInt, Val.toArr] at hb
          refine ⟨?_, by simp [AExp.sym, Term.closed, ka, ki]⟩
          simp [AExp.eval, AExp.sym, ea, ei, hx, hn, Res.int, Res.arr, bind, Except.bind,
            inBounds, hb, Term.eval, Val.toArr, Val.toInt]
        · cases hf
      · cases hf
    · simp at ht

theorem AExp.sym_int {Γ : TyEnv} {δ : Var → Term} {α : Var → Val} {σ : Store}
    (hd : describes Γ δ α σ) (hσ : σ.wt Γ) {e : AExp} (he : e.isInt Γ = true)
    (hc : condsHold α (e.sym δ).2) :
    ∃ n, e.eval σ = .ok (.int n) ∧ (e.sym δ).1.eval α [] = .int n ∧ (e.sym δ).1.closed 0 = true := by
  have he' := he
  unfold AExp.isInt at he
  split at he
  · next lo hi ht =>
    obtain ⟨h1, h2⟩ := AExp.sym_sound hd hσ e _ ht hc
    rcases AExp.eval_int hσ he' with ⟨n, hn⟩ | ⟨f, hf, _⟩
    · refine ⟨n, hn, ?_, h2⟩
      rw [hn] at h1; exact (Except.ok.inj h1).symm
    · rw [h1] at hf; cases hf
  · simp at he

theorem AExp.sym_fits {Γ : TyEnv} {δ : Var → Term} {α : Var → Val} {σ : Store}
    (hd : describes Γ δ α σ) (hσ : σ.wt Γ) {e : AExp} {t : Ty} (he : e.fits Γ t = true)
    (hc : condsHold α (e.sym δ).2) :
    e.eval σ = .ok ((e.sym δ).1.eval α []) ∧ (e.sym δ).1.closed 0 = true ∧
      ((e.sym δ).1.eval α []).hasTy t = true := by
  have he' := he
  unfold AExp.fits at he
  split at he
  · next s hs =>
    obtain ⟨h1, h2⟩ := AExp.sym_sound hd hσ e _ hs hc
    rcases AExp.eval_fits hσ he' with ⟨v, hv, tv⟩ | ⟨f, hf, _⟩
    · rw [h1] at hv; cases hv; exact ⟨h1, h2, tv⟩
    · rw [h1] at hf; cases hf
  · simp at he

theorem BExp.sym_sound {Γ : TyEnv} {δ : Var → Term} {α : Var → Val} {σ : Store}
    (hd : describes Γ δ α σ) (hσ : σ.wt Γ) :
    ∀ b : BExp, b.ok Γ = true → condsHold α (b.sym δ).2 →
      b.eval σ = .ok ((b.sym δ).1.eval α []) := by
  intro b
  induction b with
  | lit b => intros; rfl
  | var x =>
    intro h _
    obtain ⟨n, h1, h2, _⟩ := AExp.sym_int hd hσ h (by simp [AExp.sym, condsHold])
    simp only [AExp.eval, Except.ok.injEq] at h1
    simp only [AExp.sym] at h2
    simp only [BExp.eval, h1, Res.int, bind, Except.bind, BExp.sym, Form.eval, Cmp.eval, h2,
      Term.eval, Val.toInt]
    simp [bne, BEq.beq]
  | cmp c a b =>
    intro h hc
    simp only [BExp.ok, Bool.and_eq_true] at h
    simp only [BExp.sym, condsHold_append] at hc
    obtain ⟨m, h1, h2, _⟩ := AExp.sym_int hd hσ h.1 hc.1
    obtain ⟨n, h3, h4, _⟩ := AExp.sym_int hd hσ h.2 hc.2
    simp [BExp.eval, h1, h3, Res.int, bind, Except.bind, BExp.sym, Form.eval, h2, h4, Val.toInt]
  | not a ih =>
    intro h hc
    simp [BExp.eval, ih h hc, bind, Except.bind, BExp.sym, Form.eval]
  | and a b iha ihb =>
    intro h hc
    simp only [BExp.ok, Bool.and_eq_true] at h
    simp only [BExp.sym, condsHold_append] at hc
    have ha := iha h.1 hc.1
    simp only [BExp.eval, ha, bind, Except.bind, BExp.sym, Form.eval]
    cases hv : (a.sym δ).1.eval α [] with
    | false => simp
    | true =>
      have hb := ihb h.2 (by
        intro c hcm
        have := hc.2 _ (List.mem_map_of_mem hcm)
        simpa [Form.eval, hv] using this)
      simp [hb]
  | or a b iha ihb =>
    intro h hc
    simp only [BExp.ok, Bool.and_eq_true] at h
    simp only [BExp.sym, condsHold_append] at hc
    have ha := iha h.1 hc.1
    simp only [BExp.eval, ha, bind, Except.bind, BExp.sym, Form.eval]
    cases hv : (a.sym δ).1.eval α [] with
    | true => simp
    | false =>
      have hb := ihb h.2 (by
        intro c hcm
        have := hc.2 _ (List.mem_map_of_mem hcm)
        simpa [Form.eval, hv] using this)
      simp [hb]

theorem symArgs_sound {Γ : TyEnv} {δ : Var → Term} {α : Var → Val} {σ : Store}
    (hd : describes Γ δ α σ) (hσ : σ.wt Γ) :
    ∀ (es : List AExp) (ts : List Ty), argsFit Γ es ts = true → condsHold α (symArgs δ es).2 →
      evalArgs σ es = .ok ((symArgs δ es).1.map (·.eval α [])) ∧
      valsFit ((symArgs δ es).1.map (·.eval α [])) ts = true ∧
      ∀ t ∈ (symArgs δ es).1, t.closed 0 = true
  | [], [], _, _ => ⟨rfl, rfl, by simp [symArgs]⟩
  | e :: es, t :: ts, h, hc => by
    simp only [argsFit, Bool.and_eq_true] at h
    simp only [symArgs, condsHold_append] at hc
    obtain ⟨h1, h2, h3⟩ := AExp.sym_fits hd hσ h.1 hc.1
    obtain ⟨h4, h5, h6⟩ := symArgs_sound hd hσ es ts h.2 hc.2
    refine ⟨by simp [evalArgs, h1, h4, bind, Except.bind, symArgs],
      by simp [symArgs, valsFit, h3, h5], ?_⟩
    intro u hu
    simp only [symArgs, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h2
    · exact h6 u hu
  | [], _ :: _, h, _ => by simp [argsFit] at h
  | _ :: _, [], h, _ => by simp [argsFit] at h

end Troth
