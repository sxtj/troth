import Troth.VCGen

/-!
# Troth Core: symbolic execution of statements

`Fn.obs` is the obligation generator. `Fn.obs_sound`: if its obligations are valid, then the
function is `verified`.
-/

namespace Troth

/-- One obligation per condition; each may assume the earlier ones. -/
def obsOf (lbl : Nat) : List Form → Conds → List Ob
  | _, [] => []
  | hyps, c :: cs => ⟨lbl, c.1, hyps, c.2⟩ :: obsOf lbl (hyps ++ [c.2]) cs

/-- The conjuncts of a formula, so that each gets its own obligation. -/
def Form.conjs : Form → List Form
  | .and p q => p.conjs ++ q.conjs
  | .lit true => []
  | p => [p]

def clauses (kind : String) (p : Form) : Conds := p.conjs.map (kind, ·)

def Sym.assumes (st : Sym) (cs : Conds) : Sym := st.assume (cs.map (·.2))

def Sym.havoc (B : Nat) (st : Sym) : List (Var × Ty) → Sym
  | [] => st
  | (x, t) :: xs =>
    let n := st.fresh B
    ((st.set x (.var n)).assume [.hasTy (.var n) t]).havoc B xs

def dedup : List Var → List Var
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

def withTys (Γ : TyEnv) (xs : List Var) : List (Var × Ty) :=
  xs.filterMap fun x => (Γ.get x).map (x, ·)

/-- `rets` replaced by `ts`, other variables by `δ`. -/
def bindT (xs : List Var) (ts : List Term) (δ : Var → Term) : Var → Term
  | y =>
    match xs, ts with
    | x :: xs, t :: ts => if y = x then t else bindT xs ts δ y
    | _, _ => δ y

/-- `k` continues the walk after the statement falls through. -/
def Stmt.walk (P : Prog) (F : Fn) (B : Nat) : Stmt → Sym → (Sym → List Ob) → List Ob
  | .skip, st, k => k st
  | .assign l x e, st, k =>
    let r := e.sym st.look
    obsOf l st.hyps r.2 ++ k ((st.assumes r.2).set x r.1)
  | .assignB l x b, st, k =>
    let r := b.sym st.look
    let st1 := st.assumes r.2
    let n := (st1.assume [r.1]).fresh B
    obsOf l st.hyps r.2 ++
      k ((st1.assume [.hasTy (.var n) (.int 0 1), .imp r.1 (.cmp .eq (.var n) (.lit 1)),
        .imp (.not r.1) (.cmp .eq (.var n) (.lit 0))]).set x (.var n))
  | .store l a i e, st, k =>
    let ri := i.sym st.look
    let re := e.sym st.look
    let cs := ri.2 ++ re.2 ++
      [("bounds", .and (.cmp .le (.lit 0) ri.1) (.cmp .lt ri.1 (.len (st.look a))))]
    obsOf l st.hyps cs ++ k ((st.assumes cs).set a (.upd (st.look a) ri.1 re.1))
  | .seq s t, st, k => s.walk P F B st fun st => t.walk P F B st k
  | .ite l b s t, st, k =>
    let r := b.sym st.look
    let st1 := st.assumes r.2
    obsOf l st.hyps r.2 ++ s.walk P F B (st1.assume [r.1]) k ++ t.walk P F B (st1.assume [.not r.1]) k
  | .while l b inv s, st, k =>
    let st1 := st.havoc B (withTys F.env (dedup s.mods))
    let st2 := st1.assume (inv.subst st1.look).conjs
    let r := b.sym st2.look
    let st3 := st2.assumes r.2
    obsOf l st.hyps (clauses "inv-entry" (inv.subst st.look)) ++ obsOf l st2.hyps r.2 ++
      s.walk P F B (st3.assume [r.1])
        (fun st' => obsOf l st'.hyps (clauses "inv-step" (inv.subst st'.look))) ++
      k (st3.assume [.not r.1])
  | .assert l b, st, k =>
    let r := b.sym st.look
    let cs := r.2 ++ [("assert", r.1)]
    obsOf l st.hyps cs ++ k (st.assumes cs)
  | .prove l p, st, k =>
    let cs := clauses "prove" (p.subst st.look)
    obsOf l st.hyps cs ++ k (st.assumes cs)
  | .call l xs f args, st, k =>
    match P[f]? with
    | none => [⟨l, "unknown-function", st.hyps, .lit false⟩]
    | some fd =>
      let r := symArgs st.look args
      let δ := bindT (names fd.params) r.1 fun _ => .lit 0
      let cs := r.2 ++ clauses "precondition" (fd.req.subst δ)
      -- The new variables must be fresh for the arguments too.
      let st1 := (st.assumes cs).havoc (r.1.foldr (fun t n => max t.bound n) B) (xs.zip (tys fd.rets))
      let δ' := bindT (names fd.rets) (xs.map st1.look) δ
      obsOf l st.hyps cs ++ k (st1.assume (fd.ens.subst δ').conjs)
  | .ret l es, st, _ =>
    let r := symArgs st.look es
    obsOf l st.hyps (r.2 ++ clauses "postcondition" (F.ens.subst (bindT (names F.rets) r.1 .var)))

/-! ## Soundness -/

theorem obsOf_sound {α : Var → Val} {l : Nat} : ∀ {cs : Conds} {hyps : List Form},
    holdAll α hyps → allValid (obsOf l hyps cs) → condsHold α cs
  | [], _, _, _ => by simp [condsHold]
  | c :: cs, hyps, hh, hv => by
    simp only [obsOf, allValid, List.mem_cons, forall_eq_or_imp] at hv
    have hc : c.2.eval α [] = true := hv.1 α hh
    have hh' : holdAll α (hyps ++ [c.2]) :=
      holdAll_append.mpr ⟨hh, by simpa [holdAll] using hc⟩
    have ih := obsOf_sound (cs := cs) hh' hv.2
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hc
    · exact ih d hd

theorem Form.conjs_eval {α : Var → Val} : ∀ {p : Form}, holdAll α p.conjs ↔ p.eval α [] = true := by
  intro p
  induction p with
  | and p q ihp ihq =>
    simp only [Form.conjs, holdAll_append, ihp, ihq, Form.eval, Bool.and_eq_true]
  | lit b => cases b <;> simp [Form.conjs, holdAll, Form.eval]
  | _ => simp [Form.conjs, holdAll]

theorem clauses_eval {α : Var → Val} {kind : String} {p : Form} :
    condsHold α (clauses kind p) ↔ p.eval α [] = true := by
  rw [← Form.conjs_eval, condsHold_map]
  simp [clauses, Function.comp_def]

/-- The symbolic state `st`, read with `α`, describes the store `σ`. `σ₀` is the store on entry. -/
structure Rel (Γ : TyEnv) (B : Nat) (σ₀ : Store) (st : Sym) (α : Var → Val) (σ : Store) : Prop where
  look : describes Γ st.look α σ
  hyps : holdAll α st.hyps
  entry : ∀ x : Nat, x < B → α x = σ₀.get x

theorem Rel.assume {Γ : TyEnv} {B : Nat} {σ₀ : Store} {st : Sym} {α : Var → Val} {σ : Store}
    (h : Rel Γ B σ₀ st α σ) {Φ : List Form} (hΦ : holdAll α Φ) : Rel Γ B σ₀ (st.assume Φ) α σ :=
  ⟨h.look, holdAll_append.mpr ⟨h.hyps, hΦ⟩, h.entry⟩

theorem Rel.set {Γ : TyEnv} {B : Nat} {σ₀ : Store} {st : Sym} {α : Var → Val} {σ : Store}
    (h : Rel Γ B σ₀ st α σ) {x : Var} {t : Term} (ht : t.closed 0 = true) :
    Rel Γ B σ₀ (st.set x t) α (σ.set x (t.eval α [])) := by
  refine ⟨fun y hy => ?_, h.hyps, h.entry⟩
  rw [Sym.look_set, Store.get_set]
  split
  · exact ⟨ht, rfl⟩
  · exact h.look y hy

/-- Every variable of `Γ` is below `B`. -/
def TyEnv.under (Γ : TyEnv) (B : Nat) : Prop := ∀ x : Nat, Γ.has x = true → x < B

theorem Rel.put {Γ : TyEnv} {B : Nat} (hB : Γ.under B) {σ₀ : Store} {st : Sym} {α : Var → Val}
    {σ : Store} (h : Rel Γ B σ₀ st α σ) {n : Nat} (hn : st.fresh B ≤ n) (v : Val) :
    Rel Γ B σ₀ st (put α n v) σ := by
  have hn' : B ≤ n ∧ boundVars st.vars ≤ n ∧ boundAll st.hyps ≤ n := by
    unfold Sym.fresh at hn; omega
  refine ⟨fun x hx => ?_, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := h.look x hx
    refine ⟨h1, ?_⟩
    rw [h2, Term.eval_upd]
    have := lookT_bound (x := x) st.vars
    have := hB x hx
    simp only [Sym.look]
    omega
  · rw [Form.eval_upd]
    · exact h.hyps p hp
    · have := bound_le_boundAll hp; omega
  · have : x ≠ n := by omega
    simp [Troth.put, this, h.entry x hx]

theorem havoc_sound {Γ : TyEnv} {B B' : Nat} (hB : Γ.under B) (hBB : B ≤ B') {σ₀ : Store} :
    ∀ (xs : List (Var × Ty)) {st : Sym} {α : Var → Val} {σ σ' : Store}, Rel Γ B σ₀ st α σ →
      (∀ d ∈ xs, (σ'.get d.1).hasTy d.2 = true) →
      (∀ x, Γ.has x = true → x ∉ xs.map (·.1) → σ'.get x = σ.get x) →
      ∃ α', Rel Γ B σ₀ (st.havoc B' xs) α' σ' ∧
        ∀ m : Nat, m < st.fresh B' → α' m = α m
  | [], st, α, σ, σ', h, _, ha => by
    refine ⟨α, ⟨fun x hx => ?_, h.hyps, h.entry⟩, fun _ _ => rfl⟩
    rw [ha x hx (by simp)]
    exact h.look x hx
  | (x, t) :: xs, st, α, σ, σ', h, ht, ha => by
    have hp := Rel.put hB h (n := st.fresh B') (by unfold Sym.fresh; omega) (σ'.get x)
    have hv : (Term.var (st.fresh B')).eval (Troth.put α (st.fresh B') (σ'.get x)) [] = σ'.get x := by
      simp [Term.eval, Troth.put]
    have hs := Rel.set hp (x := x) (t := .var (st.fresh B')) rfl
    rw [hv] at hs
    have hs' := Rel.assume hs (Φ := [.hasTy (.var (st.fresh B')) t]) (by
      simp only [holdAll, List.mem_singleton, forall_eq, Form.eval, hv]
      exact ht (x, t) (by simp))
    obtain ⟨α', h1, h2⟩ := havoc_sound hB hBB xs hs' (fun d hd => ht d (by simp [hd])) (by
      intro y hy hn
      rw [Store.get_set]
      split
      · next e => rw [e]
      · next e => exact ha y hy (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, hn⟩))
    refine ⟨α', h1, fun m hm => ?_⟩
    have hlt : m < ((st.set x (.var (st.fresh B'))).assume [.hasTy (.var (st.fresh B')) t]).fresh B' := by
      have : st.fresh B' + 1 ≤
          ((st.set x (.var (st.fresh B'))).assume [.hasTy (.var (st.fresh B')) t]).fresh B' := by
        simp only [Sym.fresh, Sym.assume, Sym.set, boundVars, List.foldr_cons, Term.bound]
        omega
      omega
    rw [h2 m hlt]
    have : m ≠ st.fresh B' := Nat.ne_of_lt hm
    simp [Troth.put, this]

theorem mem_dedup {x : Var} : ∀ {xs : List Var}, x ∈ dedup xs ↔ x ∈ xs
  | [] => by simp [dedup]
  | y :: ys => by
    simp only [dedup]
    split
    · next h =>
      simp only [List.contains_eq_mem, decide_eq_true_eq] at h
      simp only [mem_dedup (xs := ys), List.mem_cons]
      exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ h) id⟩
    · simp [mem_dedup (xs := ys)]

theorem withTys_get {Γ : TyEnv} {xs : List Var} {d : Var × Ty} (h : d ∈ withTys Γ xs) :
    Γ.get d.1 = some d.2 := by
  simp only [withTys, List.mem_filterMap, Option.map_eq_some_iff] at h
  obtain ⟨x, _, t, ht, rfl⟩ := h
  exact ht

theorem withTys_mem {Γ : TyEnv} {xs : List Var} {x : Var} (hx : x ∈ xs) (h : Γ.has x = true) :
    x ∈ (withTys Γ xs).map (·.1) := by
  simp only [TyEnv.has, Option.isSome_iff_exists] at h
  obtain ⟨t, ht⟩ := h
  simp only [withTys, List.mem_map, List.mem_filterMap, Option.map_eq_some_iff]
  exact ⟨(x, t), ⟨x, hx, t, ht, rfl⟩, rfl⟩

/-- Substituting symbolic values into a formula of the program matches evaluating it in the store. -/
theorem scoped_subst {Γ Δ : TyEnv} {B : Nat} {σ₀ : Store} {st : Sym} {α : Var → Val} {σ : Store}
    (h : Rel Γ B σ₀ st α σ) (hΔ : ∀ x, Δ.has x = true → Γ.has x = true) {p : Form}
    (hp : p.scoped Δ = true) : (p.subst st.look).eval α [] = p.eval σ.get [] := by
  simp only [Form.scoped, Bool.and_eq_true] at hp
  exact Form.eval_subst (S := Δ.has) (fun x hx => h.look x (hΔ x hx)) p [] hp.1

theorem bindT_spec {S : Var → Bool} {δ : Var → Term} {α : Var → Val} {σ : Store} :
    ∀ {xs : List Var} {ts : List Term}, distinct xs = true → xs.length = ts.length →
      (∀ t ∈ ts, t.closed 0 = true) →
      (∀ y, S y = true → y ∉ xs → (δ y).closed 0 = true ∧ σ.get y = (δ y).eval α []) →
      ∀ y, S y = true → (bindT xs ts δ y).closed 0 = true ∧
        (σ.setMany xs (ts.map (·.eval α []))).get y = (bindT xs ts δ y).eval α []
  | [], [], _, _, _, h, y, hy => by simpa [bindT, Store.setMany] using h y hy (by simp)
  | x :: xs, t :: ts, hd, hl, hc, h, y, hy => by
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [bindT, List.map_cons, Store.setMany]
    by_cases e : y = x
    · subst e
      rw [ite_eq_left rfl, Store.get_setMany_of_not_mem hd.1, Store.get_set, ite_eq_left rfl]
      exact ⟨hc t (by simp), rfl⟩
    · rw [ite_eq_right e]
      -- Away from `x`, the store after `set x` agrees with `σ`.
      have := bindT_spec (S := fun z => S z && z != x) (δ := δ) (α := α)
        (σ := σ.set x (t.eval α [])) hd.2 hl (fun u hu => hc u (by simp [hu]))
        (fun z hz hn => by
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hz
          rw [Store.get_set, ite_eq_right hz.2]
          exact h z hz.1 (by simp only [List.mem_cons, not_or]; exact ⟨hz.2, hn⟩)) y
        (by simp [hy, e])
      exact this
  | [], _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _, _, _ => by simp at hl

theorem fits_isSome {Γ : TyEnv} {x : Var} {t : Ty}
    (h : (match Γ.get x with | some u => t.sub u | none => false) = true) : Γ.has x = true := by
  unfold TyEnv.has
  split at h <;> simp_all

theorem retsFit_distinct {Γ : TyEnv} : ∀ {xs : List Var} {ts : List Ty},
    retsFit Γ xs ts = true → distinct xs = true ∧ ∀ x ∈ xs, Γ.has x = true
  | [], _, _ => ⟨rfl, by simp⟩
  | x :: xs, t :: ts, h => by
    simp only [retsFit, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := retsFit_distinct h.2
    refine ⟨by simpa only [distinct, Bool.and_eq_true] using ⟨h.1.2, h1⟩, fun y hy => ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact fits_isSome h.1.1
    · exact h2 y hy
  | _ :: _, [], h => by simp [retsFit] at h

/-- After assigning results, reading the variables gives the results back. -/
theorem setMany_read {σ : Store} : ∀ {xs : List Var} {vs : List Val}, distinct xs = true →
    xs.length = vs.length → xs.map (σ.setMany xs vs).get = vs := by
  intro xs
  induction xs generalizing σ with
  | nil => intro vs _ h; cases vs <;> simp_all
  | cons x xs ih =>
    intro vs hd hl
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hd
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.map_cons, Store.setMany, ih hd.2 hl]
      rw [Store.get_setMany_of_not_mem hd.1, Store.get_set, ite_eq_left rfl]

theorem setMany_typed {σ : Store} : ∀ {xs : List Var} {vs : List Val} {ts : List Ty},
    distinct xs = true → xs.length = ts.length → valsFit vs ts = true →
    ∀ d ∈ xs.zip ts, ((σ.setMany xs vs).get d.1).hasTy d.2 = true := by
  intro xs
  induction xs generalizing σ with
  | nil => intro _ _ _ _ _ d hd; simp at hd
  | cons x xs ih =>
    intro vs ts hd hl hv d hm
    cases ts with
    | nil => simp at hm
    | cons t ts =>
      cases vs with
      | nil => simp [valsFit] at hv
      | cons v vs =>
        simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hd
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [valsFit, Bool.and_eq_true] at hv
        simp only [List.zip_cons_cons, List.mem_cons] at hm
        simp only [Store.setMany]
        rcases hm with rfl | hm
        · rw [Store.get_setMany_of_not_mem hd.1, Store.get_set, ite_eq_left rfl]; exact hv.1
        · exact ih hd.2 hl hv.2 d hm

theorem symArgs_length (δ : Var → Term) : ∀ es, (symArgs δ es).1.length = es.length
  | [] => rfl
  | _ :: es => by simp [symArgs, symArgs_length δ es]

theorem argsFit_length {Γ : TyEnv} : ∀ {es : List AExp} {ts : List Ty},
    argsFit Γ es ts = true → es.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    simp [argsFit_length h.2]
  | [], _ :: _, h => by simp [argsFit] at h
  | _ :: _, [], h => by simp [argsFit] at h

theorem Sym.fresh_mono (B : Nat) (st : Sym) (Φ : List Form) : st.fresh B ≤ (st.assume Φ).fresh B := by
  have : boundAll st.hyps ≤ boundAll (st.hyps ++ Φ) := by
    induction st.hyps with
    | nil => simp [boundAll]
    | cons p r ih => simp only [boundAll, List.cons_append, List.foldr_cons] at *; omega
  simp only [Sym.fresh, Sym.assume]
  omega

theorem Term.eval_lit {α : Var → Val} {ρ : List Int} {n : Int} : (Term.lit n).eval α ρ = .int n := rfl

theorem foldr_bound {B : Nat} : ∀ {ts : List Term},
    B ≤ ts.foldr (fun t n => max t.bound n) B ∧
      ∀ t ∈ ts, t.bound ≤ ts.foldr (fun t n => max t.bound n) B
  | [] => ⟨Nat.le_refl _, by simp⟩
  | t :: ts => by
    obtain ⟨h1, h2⟩ := foldr_bound (B := B) (ts := ts)
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨by omega, fun u hu => ?_⟩
    rcases hu with rfl | hu
    · omega
    · have := h2 u hu; omega

theorem has_append {Γ Δ : TyEnv} {x : Var} : TyEnv.has (Γ ++ Δ) x = (Γ.has x || Δ.has x) := by
  simp only [TyEnv.has, TyEnv.get_append]
  cases Γ.get x <;> simp

theorem has_iff {Γ : TyEnv} {x : Var} : Γ.has x = true ↔ x ∈ names Γ := by
  have := TyEnv.get_none (Γ := Γ) (x := x)
  unfold TyEnv.has
  cases h : Γ.get x <;> simp_all

/-- The contract formulas of `f`, with parameters and results replaced by terms, mean what they
mean in the store that `f` starts from. -/
theorem contract_subst {P : Prog} {f : Fn} (hf : f.Ok P) {α : Var → Val} {δ : Var → Term}
    {vs : List Val} {ts : List Term} (hl : (names f.rets).length = ts.length)
    (hc : ∀ t ∈ ts, t.closed 0 = true)
    (hδ : ∀ x, x ∈ names f.params → (δ x).closed 0 = true ∧ (f.entry vs).get x = (δ x).eval α []) :
    (f.ens.subst (bindT (names f.rets) ts δ)).eval α [] = true ↔
      f.post vs (ts.map (·.eval α [])) := by
  have hens := hf.ens
  simp only [Form.scoped, Bool.and_eq_true] at hens
  unfold Fn.post Form.holds
  rw [Form.eval_subst (S := TyEnv.has (f.params ++ f.rets))
    (β := ((f.entry vs).setMany (names f.rets) (ts.map (·.eval α []))).get) ?_ f.ens [] hens.1]
  refine bindT_spec hf.rets hl hc ?_
  intro y hy hn
  rw [has_append, Bool.or_eq_true, has_iff, has_iff] at hy
  exact hδ y (hy.resolve_right hn)

theorem walk_sound {P : Prog} (hP : P.ok = true) {F : Fn} (hF : F.Ok P) {B : Nat}
    (hB : F.env.under B) {vs₀ : List Val} :
    ∀ (s : Stmt) {st : Sym} {k : Sym → List Ob} {α : Var → Val} {σ : Store} {Q : Store → Prop},
      s.ok P F.env (tys F.rets) = true → Rel F.env B (F.entry vs₀) st α σ → σ.wt F.env →
      allValid (s.walk P F B st k) →
      (∀ st' α' σ', Rel F.env B (F.entry vs₀) st' α' σ' → σ'.wt F.env → allValid (k st') → Q σ') →
      wp P F.env s (fun rs => valsFit rs (tys F.rets) = true ∧ F.post vs₀ rs) Q σ := by
  intro s
  induction s with
  | skip => intro st k α σ Q _ hr hσ hv hk; exact hk st α σ hr hσ hv
  | assign l x e =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    have hc := obsOf_sound hr.hyps hv.1
    simp only [Stmt.ok] at hs
    split at hs
    · next t ht =>
      obtain ⟨h1, h2, h3⟩ := AExp.sym_fits hr.look hσ hs hc
      refine ⟨_, h1, hk _ α _ (Rel.set (hr.assume (condsHold_map.mp hc)) h2)
        (Store.wt_set hσ fun u hu => ?_) hv.2⟩
      rw [ht] at hu; cases hu; exact h3
    · simp at hs
  | assignB l x b =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    have hc := obsOf_sound hr.hyps hv.1
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hb := BExp.sym_sound hr.look hσ b hs.1 hc
    refine ⟨_, hb, ?_⟩
    generalize hn : ((st.assumes (b.sym st.look).2).assume [(b.sym st.look).1]).fresh B = n at hv
    generalize hw : (b.sym st.look).1.eval α [] = w
    have hr1 := hr.assume (condsHold_map.mp hc)
    have hle : (st.assumes (b.sym st.look).2).fresh B ≤ n := by
      rw [← hn]; exact Sym.fresh_mono B _ _
    have hbd : (b.sym st.look).1.bound ≤ n := by
      rw [← hn]
      have : (b.sym st.look).1.bound ≤ boundAll ((st.assumes (b.sym st.look).2).hyps ++ [(b.sym st.look).1]) :=
        bound_le_boundAll (by simp)
      simp only [Sym.fresh, Sym.assume]
      omega
    have hr2 := Rel.put hB hr1 hle (.int (if w then 1 else 0))
    have hval : (Term.var n).eval (Troth.put α n (.int (if w then 1 else 0))) [] =
        .int (if w then 1 else 0) := by simp [Term.eval, Troth.put]
    have hw' : (b.sym st.look).1.eval (Troth.put α n (.int (if w then 1 else 0))) [] = w := by
      rw [Form.eval_upd hbd, hw]
    have hr3 := hr2.assume (Φ := [.hasTy (.var n) (.int 0 1), .imp (b.sym st.look).1 (.cmp .eq (.var n) (.lit 1)),
        .imp (.not (b.sym st.look).1) (.cmp .eq (.var n) (.lit 0))]) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [Form.eval, hval, hw', Cmp.eval, Val.toInt, Term.eval_lit] <;>
        cases w <;> simp [Val.hasTy, inRange])
    have hr4 := Rel.set hr3 (x := x) (t := .var n) rfl
    rw [hval] at hr4
    refine hk _ _ _ hr4 (Store.wt_set hσ fun u hu => ?_) hv.2
    have h1 := hs.2
    rw [hu] at h1
    exact Ty.sub_sound h1 (by cases w <;> simp [Val.hasTy, inRange])
  | store l a i e =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    have hc := obsOf_sound hr.hyps hv.1
    have hc' := hc
    simp only [condsHold_append] at hc'
    simp only [Stmt.ok] at hs
    split at hs
    · next lo hi ha =>
      simp only [Bool.and_eq_true] at hs
      obtain ⟨n, h1, h2, h3⟩ := AExp.sym_int hr.look hσ hs.1 hc'.1.1
      obtain ⟨h4, h5, h6⟩ := AExp.sym_fits hr.look hσ hs.2 hc'.1.2
      obtain ⟨m, hm, hmr⟩ := Val.int_of_hasTy h6
      obtain ⟨ka, ea⟩ := hr.look a (by simp [TyEnv.has, ha])
      obtain ⟨xs, hxs, hxl, hxr⟩ := Val.arr_of_hasTy (hσ a _ ha)
      rw [hm] at h4
      have hbnd := hc'.2 _ (List.mem_singleton.mpr rfl)
      simp only [Form.eval, Cmp.eval, Term.eval, h2, ← ea, hxs, Val.toInt, Val.toArr] at hbnd
      refine ⟨n, m, xs, h1, h4, hxs, by simpa [inBounds] using hbnd, ?_⟩
      have hr1 := Rel.set (hr.assume (condsHold_map.mp hc)) (x := a)
        (t := .upd (st.look a) (i.sym st.look).1 (e.sym st.look).1) (by
          simp [Term.closed, ka, h3, h5])
      simp only [Term.eval, h2, hm, ← ea, hxs, Val.toInt, Val.toArr] at hr1
      refine hk _ α _ hr1 (Store.wt_set hσ fun u hu => ?_) hv.2
      rw [ha] at hu
      cases hu
      simp [Val.hasTy, setI_length, hxl, setI_range hxr hmr]
    · simp at hs
  | seq s t ihs iht =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    exact ihs hs.1 hr hσ hv fun st' α' σ' hr' hσ' hv' => iht hs.2 hr' hσ' hv' hk
  | ite l b s t ihs iht =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hc := obsOf_sound hr.hyps hv.1.1
    have hb := BExp.sym_sound hr.look hσ b hs.1.1 hc
    have hr1 := hr.assume (condsHold_map.mp hc)
    refine ⟨_, hb, fun h => ihs hs.1.2 (hr1.assume ?_) hσ hv.1.2 hk,
      fun h => iht hs.2 (hr1.assume ?_) hσ hv.2 hk⟩
    · simpa [holdAll] using h
    · simpa [holdAll, Form.eval] using h
  | «while» l b inv s ih =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    obtain ⟨⟨⟨hv1, hv2⟩, hv3⟩, hv4⟩ := hv
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hinv : ∀ {st' α' σ'}, Rel F.env B (F.entry vs₀) st' α' σ' →
        (inv.subst st'.look).eval α' [] = inv.eval σ'.get [] :=
      fun h => scoped_subst h (fun _ h => h) hs.1.2
    refine ⟨?_, fun σ' hσ' ha hi => ?_⟩
    · have := clauses_eval.mp (obsOf_sound hr.hyps hv1)
      rwa [hinv hr] at this
    obtain ⟨α', hr1, _⟩ := havoc_sound hB (Nat.le_refl B) (withTys F.env (dedup s.mods)) (σ' := σ') hr
      (fun d hd => hσ' d.1 d.2 (withTys_get hd)) (fun x hx hn => ha x fun hm =>
        hn (withTys_mem (mem_dedup.mpr hm) hx))
    have hr2 := hr1.assume (Φ := (inv.subst (st.havoc B (withTys F.env (dedup s.mods))).look).conjs)
      (Form.conjs_eval.mpr (by rw [hinv hr1]; exact hi))
    have hc := obsOf_sound hr2.hyps hv2
    have hb := BExp.sym_sound hr2.look hσ' b hs.1.1 hc
    have hr3 := hr2.assume (condsHold_map.mp hc)
    refine ⟨_, hb, fun h => ih hs.2 (hr3.assume ?_) hσ' hv3 ?_, fun h => hk _ α' σ' (hr3.assume ?_) hσ' hv4⟩
    · simpa [holdAll] using h
    · intro st' α'' σ'' hr' _ hv'
      have := clauses_eval.mp (obsOf_sound hr'.hyps hv')
      rwa [hinv hr'] at this
    · simpa [holdAll, Form.eval] using h
  | assert l b =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    have hc := obsOf_sound hr.hyps hv.1
    have hc' := condsHold_append.mp hc
    have hb := BExp.sym_sound hr.look hσ b hs hc'.1
    have h := hc'.2 _ (List.mem_singleton.mpr rfl)
    simp only at h
    rw [h] at hb
    exact ⟨hb, hk _ α σ (hr.assume (condsHold_map.mp hc)) hσ hv.2⟩
  | prove l p =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    have hc := obsOf_sound hr.hyps hv.1
    have hp := clauses_eval.mp hc
    rw [scoped_subst hr (fun _ h => h) hs] at hp
    exact ⟨hp, hk _ α σ (hr.assume (condsHold_map.mp hc)) hσ hv.2⟩
  | call l xs f args =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.ok] at hs
    split at hs
    · next fd hfd =>
      simp only [Bool.and_eq_true] at hs
      have hfok := Fn.ok_iff (List.all_eq_true.mp hP fd (List.mem_of_getElem? hfd))
      simp only [Stmt.walk, hfd, allValid_append] at hv
      have hc := obsOf_sound hr.hyps hv.1
      have hc' := condsHold_append.mp hc
      obtain ⟨h1, h2, h3⟩ := symArgs_sound hr.look hσ args _ hs.1 hc'.1
      have hreq := clauses_eval.mp hc'.2
      -- The arguments describe the callee's parameters.
      have hd := hfok.names
      simp only [Fn.env, names, List.map_append] at hd
      have hd := (distinct_append hd).1
      have hlen : (names fd.params).length = (symArgs st.look args).1.length := by
        rw [symArgs_length, argsFit_length hs.1]; simp [names, tys]
      have hpar : ∀ (α' : Var → Val), (∀ t ∈ (symArgs st.look args).1, t.eval α' [] = t.eval α []) →
          ∀ x, x ∈ names fd.params →
          (bindT (names fd.params) (symArgs st.look args).1 (fun _ => .lit 0) x).closed 0 = true ∧
          (fd.entry ((symArgs st.look args).1.map (·.eval α []))).get x =
            (bindT (names fd.params) (symArgs st.look args).1 (fun _ => .lit 0) x).eval α' [] := by
        intro α' hα x hx
        have := bindT_spec (S := fun y => (names fd.params).contains y) (δ := fun _ => .lit 0) (α := α')
          (σ := Store.setMany [] (fd.locals.map (·.1)) (fd.locals.map (·.2.default)))
          (xs := names fd.params) (ts := (symArgs st.look args).1) hd hlen h3
          (fun y hy hn => by simp_all) x (by simpa using hx)
        rw [List.map_congr_left hα] at this
        exact this
      refine ⟨_, fd, h1, hfd, ?_, fun rs hrs hpost => ?_⟩
      · have hscope := hfok.req
        simp only [Form.scoped, Bool.and_eq_true] at hscope
        have := hpar α (fun _ _ => rfl)
        rw [Form.eval_subst (S := TyEnv.has fd.params) (fun x hx => this x (has_iff.mp hx)) fd.req []
          hscope.1] at hreq
        exact hreq
      · obtain ⟨hdx, hhas⟩ := retsFit_distinct hs.2
        have hrl : xs.length = rs.length := by rw [retsFit_length hs.2, valsFit_length hrs]
        have hr1 := hr.assume (condsHold_map.mp hc)
        obtain ⟨hB1, hB2⟩ := foldr_bound (B := B) (ts := (symArgs st.look args).1)
        obtain ⟨α', hr2, hα⟩ := havoc_sound hB hB1 (xs.zip (tys fd.rets)) (σ' := σ.setMany xs rs) hr1
          (setMany_typed hdx (retsFit_length hs.2) hrs) (fun x _ hn => by
            refine Store.get_setMany_of_not_mem fun hm => hn ?_
            rw [List.map_fst_zip (Nat.le_of_eq (retsFit_length hs.2))]
            exact hm)
        have hargs : ∀ t ∈ (symArgs st.look args).1, t.eval α' [] = t.eval α [] := by
          intro t ht
          refine Term.eval_congr (S := below t.bound) (fun x hx => hα x ?_) t []
            (Term.vars_of_bound t (Nat.le_refl _))
          simp only [below, decide_eq_true_eq] at hx
          have h4 := hB2 t ht
          have h5 : ∀ (B' : Nat) (st' : Sym), B' ≤ st'.fresh B' := fun B' st' => by
            unfold Sym.fresh; omega
          exact Nat.lt_of_lt_of_le hx (Nat.le_trans h4 (h5 _ _))
        have hread : (xs.map ((st.assumes ((symArgs st.look args).2 ++ clauses "precondition"
            (fd.req.subst (bindT (names fd.params) (symArgs st.look args).1 fun _ => .lit 0)))).havoc
            ((symArgs st.look args).1.foldr (fun t n => max t.bound n) B) (xs.zip (tys fd.rets))).look).map
            (·.eval α' []) = rs := by
          rw [List.map_map, ← setMany_read (σ := σ) hdx hrl]
          exact List.map_congr_left fun x hx => ((hr2.look x (hhas x hx)).2).symm
        refine hk _ α' _ (hr2.assume (Form.conjs_eval.mpr ?_)) (Store.wt_setMany hσ hs.2 hrs) hv.2
        rw [contract_subst hfok (vs := (symArgs st.look args).1.map (·.eval α [])) ?_ ?_ (hpar α' hargs),
          hread]
        · exact hpost
        · rw [List.length_map, retsFit_length hs.2]; simp [names, tys]
        · intro t ht
          simp only [List.mem_map] at ht
          obtain ⟨x, hx, rfl⟩ := ht
          exact (hr2.look x (hhas x hx)).1
    · simp at hs
  | ret l es =>
    intro st k α σ Q hs hr hσ hv hk
    simp only [Stmt.walk] at hv
    have hc := condsHold_append.mp (obsOf_sound hr.hyps hv)
    obtain ⟨h1, h2, h3⟩ := symArgs_sound hr.look hσ es _ hs hc.1
    refine ⟨_, h1, h2, ?_⟩
    have hens := clauses_eval.mp hc.2
    refine (contract_subst hF ?_ h3 ?_).mp hens
    · rw [symArgs_length, argsFit_length hs]; simp [names, tys]
    · intro x hx
      refine ⟨rfl, ?_⟩
      have : F.env.has x = true := by
        rw [Fn.env, has_append, has_iff.mpr hx, Bool.true_or]
      simp only [Term.eval, hr.entry x (hB x this)]

/-! ## Obligations of a function -/

def Fn.base (f : Fn) : Nat := f.env.foldr (fun d n => max (d.1 + 1) n) 0

theorem under_base (Γ : TyEnv) : Γ.under (Γ.foldr (fun d n => max (d.1 + 1) n) 0) := by
  intro x hx
  induction Γ with
  | nil => simp [TyEnv.has, TyEnv.get] at hx
  | cons d r ih =>
    simp only [List.foldr_cons]
    by_cases e : x = d.1
    · subst e; omega
    · have : TyEnv.has r x = true := by simpa [TyEnv.has, TyEnv.get, e] using hx
      have := ih this
      omega

def Fn.initHyps (f : Fn) : List Form :=
  f.params.map (fun d => .hasTy (.var d.1) d.2) ++ f.req.conjs

/-- The proof obligations of a function. -/
def Fn.obs (P : Prog) (f : Fn) : List Ob :=
  f.body.walk P f f.base ⟨[], f.initHyps⟩ fun st => [⟨0, "no-return", st.hyps, .lit false⟩]

theorem Fn.obs_sound {P : Prog} (hP : P.ok = true) {f : Fn} (hf : f ∈ P)
    (h : allValid (f.obs P)) : f.verified P := by
  intro vs hv hreq
  have hfok := Fn.ok_iff (List.all_eq_true.mp hP f hf)
  have hwt := Fn.entry_wt hfok hv
  refine walk_sound hP hfok (under_base f.env) f.body hfok.body (α := (f.entry vs).get)
    ⟨fun x _ => ⟨rfl, rfl⟩, ?_, fun _ _ => rfl⟩ hwt h ?_
  · refine holdAll_append.mpr ⟨?_, Form.conjs_eval.mpr hreq⟩
    intro p hp
    simp only [List.mem_map] at hp
    obtain ⟨d, hd, rfl⟩ := hp
    -- A parameter's declared type is the one that `env` gives it.
    have hn := hfok.names
    simp only [Fn.env, names, List.map_append] at hn
    have hget : ∀ {Δ : TyEnv}, distinct (names Δ) = true → d ∈ Δ → Δ.get d.1 = some d.2 := by
      intro Δ hΔ hm
      induction Δ with
      | nil => simp at hm
      | cons e r ih =>
        simp only [names, List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true',
          List.contains_eq_mem, decide_eq_false_iff_not] at hΔ
        simp only [List.mem_cons] at hm
        simp only [TyEnv.get]
        rcases hm with rfl | hm
        · simp
        · have : d.1 ≠ e.1 := fun h => hΔ.1 (h ▸ List.mem_map_of_mem hm)
          simp [this, ih hΔ.2 hm]
    have := hget (distinct_append hn).1 hd
    exact hwt d.1 d.2 (by rw [Fn.env, TyEnv.get_append, this, Option.some_or])
  · intro st' α' σ' hr _ hv'
    have := hv' _ (List.mem_singleton.mpr rfl) α' hr.hyps
    simp [Form.eval] at this

end Troth
