import Troth.VCGen

/-!
# Troth Core: symbolic execution of statements

`Fn.obs` is the obligation generator. `Fn.obs_sound`: if its obligations are valid, then the
function is `verified`.
-/

namespace Troth

/-- One obligation per condition; each may assume the earlier ones. -/
def obsOf (lbl : Nat) (vars : List (Var × Term)) : List Form → Conds → List Ob
  | _, [] => []
  | hyps, c :: cs => ⟨lbl, c.1, vars, hyps, c.2⟩ :: obsOf lbl vars (hyps ++ [c.2]) cs

/-- The conjuncts of a formula, so that each gets its own obligation. -/
def Form.conjs : Form → List Form
  | .and p q => p.conjs ++ q.conjs
  | .lit true => []
  | p => [p]

def clauses (kind : String) (p : Form) : Conds := p.conjs.map (kind, ·)

def Sym.assumes (st : Sym) (cs : Conds) : Sym := st.assume (cs.map (·.2))

/-- Gives new values to variables, of which nothing is known but the type, and not even that unless they are `live`. -/
def Sym.havoc (B : Nat) (st : Sym) (xs : List (Var × Ty)) (live : Var → Bool := fun _ => true) : Sym :=
  match xs with
  | [] => st
  | (x, t) :: xs =>
    let n := st.fresh B
    ({ st.set x (.var n) with next := n + 1 }.assume (if live x then [.hasTy (.var n) t] else [])).havoc B xs live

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

/-- What a call must establish if the caller `F` claims to return. `δ` gives the arguments. -/
def callClaim (F fd : Fn) (δ : Var → Term) : Conds :=
  match F.dec with
  | none => []
  | some (r, t) =>
    match fd.dec with
    | none => [("decreases", .lit false)]
    | some (r', t') =>
      if r' < r then []
      else if r' = r then [("decreases", .and (.cmp .le (.lit 0) t) (.cmp .lt (t'.subst δ) t))]
      else [("decreases", .lit false)]

/-- New variables will be fresh for `c` too. -/
def Sym.reserve (B : Nat) (c : Form) (st : Sym) : Sym := { st with next := (st.assume [c]).fresh B }

/-- Equality of two values of a type. -/
def Ty.same : Ty → Term → Term → Form
  | .int _ _ => .cmp .eq
  | .arr _ _ => .aeq

def pairs : List Form → List Form
  | p :: q :: ps => .and p q :: pairs ps
  | ps => ps

/-- `ps` under the condition `c`. Up to 256 in one formula, because formulas from nested branches would repeat `c`. As a
balanced tree, because the search refuses deep formulas. -/
def under (c : Form) (ps : List Form) : List Form := (Nat.repeat pairs 8 ps).map (.imp c)

def AExp.mentions (x : Var) : AExp → Bool
  | .lit _ => false
  | .var y => y == x
  | .bin _ _ _ a b | .idx a b => a.mentions x || b.mentions x
  | .cast _ _ a | .len a => a.mentions x

def BExp.mentions (x : Var) : BExp → Bool
  | .lit _ => false
  | .var y => y == x
  | .cmp _ a b => a.mentions x || b.mentions x
  | .not a => a.mentions x
  | .and a b | .or a b => a.mentions x || b.mentions x

def Form.mentions (x : Var) (p : Form) : Bool := !p.vars (· != x)
def Term.mentions (x : Var) (t : Term) : Bool := !t.vars (· != x)

/-- Whether a statement may read `x`. Not proved, and only as important as `live` in `Sym.join`. -/
def Stmt.mentions (x : Var) : Stmt → Bool
  | .skip => false
  | .assign _ _ e => e.mentions x
  | .assignB _ _ b | .assert _ b => b.mentions x
  | .store _ a i e => a == x || i.mentions x || e.mentions x
  | .fill _ _ e n => e.mentions x || n.mentions x
  | .seq s t => s.mentions x || t.mentions x
  | .ite _ b s t => b.mentions x || s.mentions x || t.mentions x
  | .while _ b inv dec s => b.mentions x || inv.mentions x || dec.any (·.mentions x) || s.mentions x
  | .prove _ p => p.mentions x
  | .call _ _ _ es | .ret _ es => es.any (·.mentions x)

/-- The state after a branch on `c` in the state `st`, if the branches end in `s` and `t`. Variables that differ get
new values, and what each branch learned holds under its condition. If a variable isn't `live`, nothing is said about
its new value. This is sound for every choice of `live`. -/
def Sym.join (Γ : TyEnv) (B : Nat) (live : Var → Bool) (c : Form) (st s t : Sym) : Sym :=
  -- In reverse, so that a message shows the variables of the source last.
  let differ := withTys Γ ((names Γ).reverse.filter fun x => s.look x != t.look x)
  -- Without what was known before and the condition.
  let learned := fun (e : Sym) => e.hyps.drop (st.hyps.length + 1)
  let j := { s with
    hyps := st.hyps ++ under c (learned s) ++ under (.not c) (learned t)
    next := max s.next t.next }.havoc (max (s.fresh B) (t.fresh B)) differ live
  j.assume ((differ.filter fun d => live d.1).flatMap fun d =>
    [.imp c (d.2.same (j.look d.1) (s.look d.1)), .imp (.not c) (d.2.same (j.look d.1) (t.look d.1))])

/-- The obligations of a statement that starts in the state `st`, and the state after it, unless it always returns.
`live` says which variables what comes after it may read. -/
def Stmt.walk (P : Prog) (F : Fn) (B : Nat) : Stmt → (Var → Bool) → Sym → List Ob × Option Sym
  | .skip, _, st => ([], some st)
  | .assign l x e, _, st =>
    let r := e.sym st.look
    (obsOf l st.vars st.hyps r.2, some ((st.assumes r.2).set x r.1))
  | .assignB l x b, _, st =>
    let r := b.sym st.look
    let st1 := st.assumes r.2
    let n := (st1.assume [r.1]).fresh B
    (obsOf l st.vars st.hyps r.2,
      some ({ st1 with next := n + 1 }.assume [.hasTy (.var n) (.int 0 1),
        .imp r.1 (.cmp .eq (.var n) (.lit 1)), .imp (.not r.1) (.cmp .eq (.var n) (.lit 0))]
        |>.set x (.var n)))
  | .store l a i e, _, st =>
    let ri := i.sym st.look
    let re := e.sym st.look
    let cs := ri.2 ++ re.2 ++
      [("bounds", .and (.cmp .le (.lit 0) ri.1) (.cmp .lt ri.1 (.len (st.look a).base)))]
    (obsOf l st.vars st.hyps cs, some ((st.assumes cs).set a (.upd (st.look a) ri.1 re.1)))
  | .fill l a e i, _, st =>
    let re := e.sym st.look
    let ri := i.sym st.look
    let cs := re.2 ++ ri.2
    let st1 := (st.assumes cs).havoc ([re.1, ri.1].foldr (fun t n => max t.bound n) B)
      (withTys F.env [a])
    (obsOf l st.vars st.hyps cs, some (st1.assume [.cmp .eq (.len (st1.look a)) ri.1,
      .all (.lit 0) ri.1 (.cmp .eq (.sel (st1.look a) (.bvar 0)) re.1)]))
  | .seq s t, live, st =>
    match s.walk P F B (fun x => live x || t.mentions x) st with
    | (os, none) => (os, none)
    | (os, some st1) =>
      let r := t.walk P F B live st1
      (os ++ r.1, r.2)
  | .ite l b s t, live, st =>
    let r := b.sym st.look
    let st1 := (st.assumes r.2).reserve B r.1
    let rs := s.walk P F B live (st1.assume [r.1])
    -- The other side uses other names for its new variables.
    let rt := t.walk P F B live { st1.assume [.not r.1] with next := max st1.next (rs.2.elim 0 (·.next)) }
    (obsOf l st.vars st.hyps r.2 ++ rs.1 ++ rt.1,
      match rs.2, rt.2 with
      | some s1, some t1 => some (st1.join F.env B live r.1 s1 t1)
      | some s1, none => some s1
      | none, r => r)
  | .while l b inv dec s, _, st =>
    -- What comes after an iteration forgets the other variables.
    let live := fun x => inv.mentions x || dec.any (·.mentions x)
    let st1 := st.havoc B (withTys F.env (dedup s.mods))
    let st2 := st1.assume (inv.subst st1.look).conjs
    let r := b.sym st2.look
    let st3 := st2.assumes r.2
    let entry := obsOf l st.vars st.hyps (clauses "inv-entry" (inv.subst st.look))
    let step := fun (st' : Sym) => clauses "inv-step" (inv.subst st'.look)
    (entry ++ obsOf l st2.vars st2.hyps r.2 ++
      (match dec with
      | some t =>
        let st4 := st3.assume [r.1]
        let t0 := t.subst st4.look
        -- Variables created in the body must be fresh for the measure at the start.
        let r := s.walk P F B live { st4 with next := max st4.next t0.bound }
        obsOf l st4.vars st4.hyps [("decreases", .cmp .le (.lit 0) t0)] ++ r.1 ++
          r.2.elim [] fun st' =>
            obsOf l st'.vars st'.hyps (step st' ++ [("decreases", .cmp .lt (t.subst st'.look) t0)])
      | none =>
        let r := s.walk P F B live (st3.assume [r.1])
        (if F.dec.isSome then [⟨l, "decreases", st3.vars, st3.hyps, .lit false⟩] else []) ++ r.1 ++
          r.2.elim [] fun st' => obsOf l st'.vars st'.hyps (step st')),
      some (st3.assume [.not r.1]))
  | .assert l b, _, st =>
    let r := b.sym st.look
    let cs := r.2 ++ [("assert", r.1)]
    (obsOf l st.vars st.hyps cs, some (st.assumes cs))
  | .prove l p, _, st =>
    let cs := clauses "prove" (p.subst st.look)
    (obsOf l st.vars st.hyps cs, some (st.assumes cs))
  | .call l xs f args, _, st =>
    match P[f]? with
    | none => ([⟨l, "unknown-function", st.vars, st.hyps, .lit false⟩], none)
    | some fd =>
      let r := symArgs st.look args
      let δ := bindT (names fd.params) r.1 fun _ => .lit 0
      let cs := r.2 ++ clauses "precondition" (fd.req.subst δ) ++ callClaim F fd δ
      -- The new variables must be fresh for the arguments too.
      let st1 := (st.assumes cs).havoc (r.1.foldr (fun t n => max t.bound n) B) (xs.zip (tys fd.rets))
      let δ' := bindT (names fd.rets) (xs.map st1.look) δ
      (obsOf l st.vars st.hyps cs, some (st1.assume (fd.ens.subst δ').conjs))
  | .ret l es, _, st =>
    let r := symArgs st.look es
    -- Messages can say `result`.
    (obsOf l (st.vars ++ (names F.rets).zip r.1) st.hyps (r.2 ++ clauses "postcondition" (F.ens.subst (bindT (names F.rets) r.1 .var))), none)

/-! ## Soundness -/

theorem obsOf_sound {α : Var → Val} {l : Nat} {vars : List (Var × Term)} : ∀ {cs : Conds} {hyps : List Form},
    holdAll α hyps → allValid (obsOf l vars hyps cs) → condsHold α cs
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

theorem Sym.look_bound {B x : Nat} (st : Sym) (h : x < B) : (st.look x).bound ≤ st.fresh B := by
  have := lookT_bound (x := x) st.vars
  simp only [Sym.look, Sym.fresh]
  omega

theorem Sym.hyp_bound {st : Sym} {p : Form} (B : Nat) (h : p ∈ st.hyps) : p.bound ≤ st.fresh B := by
  have := bound_le_boundAll h
  unfold Sym.fresh
  omega

/-- In `σ`, the variables of `xs` can have any value of their type, and `st` describes the others. -/
theorem havoc_sound {Γ : TyEnv} {B B' : Nat} {live : Var → Bool} (hB : Γ.under B) (hBB : B ≤ B') {σ₀ σ : Store} :
    ∀ (xs : List (Var × Ty)) {st : Sym} {α : Var → Val},
      (∀ x, Γ.has x = true → x ∉ xs.map (·.1) →
        (st.look x).closed 0 = true ∧ σ.get x = (st.look x).eval α []) →
      holdAll α st.hyps → (∀ x : Nat, x < B → α x = σ₀.get x) →
      (∀ d ∈ xs, (σ.get d.1).hasTy d.2 = true) →
      ∃ α', Rel Γ B σ₀ (st.havoc B' xs live) α' σ ∧ st.next ≤ (st.havoc B' xs live).next ∧
        ∀ m : Nat, m < st.fresh B' → α' m = α m
  | [], st, α, hl, hh, he, _ => ⟨α, ⟨fun x hx => hl x hx (by simp), hh, he⟩, Nat.le_refl _, fun _ _ => rfl⟩
  | (x, t) :: xs, st, α, hl, hh, he, ht => by
    have hn : B' ≤ st.fresh B' := by unfold Sym.fresh; omega
    have hv : (Term.var (st.fresh B')).eval (put α (st.fresh B') (σ.get x)) [] = σ.get x := by
      simp [Term.eval, put]
    obtain ⟨α', h1, h0, h2⟩ := havoc_sound hB hBB (σ₀ := σ₀) xs
      (st := { st.set x (.var (st.fresh B')) with next := st.fresh B' + 1 }.assume
        (if live x then [.hasTy (.var (st.fresh B')) t] else []))
      (α := put α (st.fresh B') (σ.get x)) (fun y hy hm => by
        show ((st.set x (.var (st.fresh B'))).look y).closed 0 = true ∧
          σ.get y = ((st.set x (.var (st.fresh B'))).look y).eval _ []
        rw [Sym.look_set]
        split
        · next e => exact ⟨rfl, by rw [hv, e]⟩
        · next e =>
          obtain ⟨h1, h2⟩ := hl y hy (by simp only [List.map_cons, List.mem_cons, not_or]; exact ⟨e, hm⟩)
          exact ⟨h1, by rw [h2, Term.eval_upd (st.look_bound (Nat.lt_of_lt_of_le (hB y hy) hBB))]⟩)
      (holdAll_append.mpr ⟨fun p hp => by rw [Form.eval_upd (Sym.hyp_bound (st := st) B' hp)]; exact hh p hp,
        by split <;> simp [holdAll, Form.eval, hv, ht (x, t) (by simp)]⟩)
      (fun y hy => by
        have : y ≠ st.fresh B' := by omega
        simp [put, this, he y hy])
      (fun d hd => ht d (by simp [hd]))
    refine ⟨α', h1, ?_, fun m hm => ?_⟩
    · refine Nat.le_trans ?_ h0
      simp only [Sym.assume, Sym.fresh]
      omega
    rw [h2 m (by simp only [Sym.assume, Sym.fresh] at hm ⊢; omega)]
    have : m ≠ st.fresh B' := Nat.ne_of_lt hm
    simp [put, this]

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
  exact Form.eval_subst (S := Δ.has) (fun x hx => h.look x (hΔ x hx)) p [] hp.1.1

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
    (β := ((f.entry vs).setMany (names f.rets) (ts.map (·.eval α []))).get) ?_ f.ens [] hens.1.1]
  refine bindT_spec hf.rets hl hc ?_
  intro y hy hn
  rw [has_append, Bool.or_eq_true, has_iff, has_iff] at hy
  exact hδ y (hy.resolve_right hn)

/-- `st'` with `α'` comes later in the walk than `st` with `α`, so variables that existed keep their
values. -/
def Later (st : Sym) (α : Var → Val) (st' : Sym) (α' : Var → Val) : Prop :=
  st.next ≤ st'.next ∧ ∀ m : Nat, m < st.next → α' m = α m

theorem Later.refl {st st' : Sym} {α : Var → Val} (h : st'.next = st.next) : Later st α st' α :=
  ⟨by omega, fun _ _ => rfl⟩

theorem Later.trans {st₁ st₂ st₃ : Sym} {α₁ α₂ α₃ : Var → Val} (h : Later st₁ α₁ st₂ α₂)
    (h' : Later st₂ α₂ st₃ α₃) : Later st₁ α₁ st₃ α₃ :=
  ⟨Nat.le_trans h.1 h'.1, fun m hm => by rw [h'.2 m (Nat.lt_of_lt_of_le hm h.1), h.2 m hm]⟩

theorem Later.eval {st st' : Sym} {α α' : Var → Val} (h : Later st α st' α') {p : Form} (hp : p.bound ≤ st.next) :
    p.eval α' [] = p.eval α [] :=
  Form.eval_congr (S := below p.bound) (fun x hx => h.2 x (Nat.lt_of_lt_of_le (of_decide_eq_true hx) hp)) p []
    (Form.vars_of_bound p (Nat.le_refl _))

theorem Rel.reserve {Γ : TyEnv} {B : Nat} {σ₀ : Store} {st : Sym} {α : Var → Val} {σ : Store}
    (h : Rel Γ B σ₀ st α σ) (c : Form) :
    Rel Γ B σ₀ (st.reserve B c) α σ ∧ Later st α (st.reserve B c) α ∧
      (∀ p ∈ (st.reserve B c).hyps, p.bound ≤ (st.reserve B c).next) ∧ c.bound ≤ (st.reserve B c).next :=
  ⟨⟨h.look, h.hyps, h.entry⟩, ⟨by simp only [Sym.reserve, Sym.fresh, Sym.assume]; omega, fun _ _ => rfl⟩,
    fun p hp => Sym.hyp_bound (st := st.assume [c]) B (List.mem_append_left _ hp),
    Sym.hyp_bound (st := st.assume [c]) B (by simp [Sym.assume])⟩

theorem Ty.same_eval {α : Var → Val} {a b : Term} (h : a.eval α [] = b.eval α []) :
    ∀ t : Ty, (t.same a b).eval α [] = true
  | .int _ _ | .arr _ _ => by simp [Ty.same, Form.eval, Cmp.eval, h]

theorem pairs_eval {α : Var → Val} : ∀ {ps : List Form}, holdAll α ps → holdAll α (pairs ps)
  | [], h | [_], h => h
  | p :: q :: ps, h => by
    simp only [holdAll, List.forall_mem_cons, pairs, Form.eval, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, pairs_eval h.2.2⟩

theorem under_eval {α : Var → Val} {c : Form} {ps : List Form} (h : c.eval α [] = true → holdAll α ps) :
    holdAll α (under c ps) := by
  have rep : ∀ n, holdAll α ps → holdAll α (Nat.repeat pairs n ps) := fun n h => by
    induction n with
    | zero => exact h
    | succ n ih => exact pairs_eval ih
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  cases hc : c.eval α [] <;> simp [Form.eval, hc]
  exact rep 8 (h hc) q hq

/-- After a branch on `c`, in which `e` is where the side that was taken ends, the joined state describes the store. -/
theorem join_sound {Γ : TyEnv} {B : Nat} {live : Var → Bool} (hB : Γ.under B) {σ₀ σ : Store} {c : Form} {st s t e : Sym}
    {α : Var → Val} (hr : Rel Γ B σ₀ e α σ) (hσ : σ.wt Γ) (hst : holdAll α st.hyps) (hc : c.bound ≤ e.next)
    (he : e = s ∧ c.eval α [] = true ∨ e = t ∧ c.eval α [] = false) :
    ∃ α', Rel Γ B σ₀ (st.join Γ B live c s t) α' σ ∧ Later e α (st.join Γ B live c s t) α' := by
  have hes : e = s ∨ e = t := he.imp (·.1) (·.1)
  have hle : e.next ≤ max s.next t.next ∧ e.fresh B ≤ max (s.fresh B) (t.fresh B) := by
    rcases hes with rfl | rfl <;> omega
  have hBB : B ≤ max (s.fresh B) (t.fresh B) := by unfold Sym.fresh; omega
  obtain ⟨α', h1, h2, h3⟩ := havoc_sound hB hBB (σ₀ := σ₀) (σ := σ)
    (withTys Γ ((names Γ).reverse.filter fun x => s.look x != t.look x))
    (st := { s with
      hyps := st.hyps ++ under c (s.hyps.drop (st.hyps.length + 1)) ++
        under (.not c) (t.hyps.drop (st.hyps.length + 1))
      next := max s.next t.next }) (α := α)
    (fun x hx hn => by
      have hst : s.look x = t.look x := Decidable.byContradiction fun h =>
        hn (withTys_mem (List.mem_filter.mpr ⟨List.mem_reverse.mpr (has_iff.mp hx), by simpa using h⟩) hx)
      show (s.look x).closed 0 = true ∧ _ = (s.look x).eval α []
      rcases hes with rfl | rfl
      · exact hr.look x hx
      · rw [hst]; exact hr.look x hx)
    (holdAll_append.mpr ⟨holdAll_append.mpr ⟨hst, under_eval fun h p hp => by
        rcases he with ⟨rfl, _⟩ | ⟨_, h'⟩
        · exact hr.hyps p (List.mem_of_mem_drop hp)
        · rw [h'] at h; cases h⟩,
      under_eval fun h p hp => by
        rcases he with ⟨_, h'⟩ | ⟨rfl, _⟩
        · simp [Form.eval, h'] at h
        · exact hr.hyps p (List.mem_of_mem_drop hp)⟩)
    hr.entry (fun d hd => hσ d.1 d.2 (withTys_get hd))
  have hkeep : ∀ m : Nat, m < e.fresh B ∨ m < e.next → α' m = α m := fun m hm => h3 m (by
    simp only [Sym.fresh] at hm hle ⊢; omega)
  have hl : Later e α (st.join Γ B live c s t) α' := ⟨Nat.le_trans hle.1 h2, fun m hm => hkeep m (.inr hm)⟩
  refine ⟨α', h1.assume ?_, hl⟩
  have hc' : c.eval α' [] = c.eval α [] := hl.eval hc
  intro p hp
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  obtain ⟨d, hd, hp⟩ := hp
  replace hd := (List.mem_filter.mp hd).1
  have hx : Γ.has d.1 = true := by simp [TyEnv.has, withTys_get hd]
  have hsame := Ty.same_eval (((h1.look d.1 hx).2.symm.trans (hr.look d.1 hx).2).trans
    (Term.eval_congr (S := below _) (fun x hx' => (hkeep x (.inl (Nat.lt_of_lt_of_le (of_decide_eq_true hx')
      (e.look_bound (hB d.1 hx))))).symm) (e.look d.1) [] (Term.vars_of_bound _ (Nat.le_refl _)))) d.2
  rcases hp with rfl | rfl <;> rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    simp only [Form.eval, hc', h, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] <;> exact hsame

theorem measure_subst {Γ : TyEnv} {B : Nat} {σ₀ : Store} {st : Sym} {α : Var → Val} {σ : Store}
    (h : Rel Γ B σ₀ st α σ) {t : Term} (ht : t.scoped Γ = true) :
    ((t.subst st.look).eval α []).toInt = t.measure σ := by
  simp only [Term.scoped, Bool.and_eq_true] at ht
  rw [Term.measure, Term.eval_subst (S := Γ.has) h.look t [] ht.1.1]

theorem allInRange_iff {lo hi : Int} {f : Int → Bool} :
    allInRange lo hi f = true ↔ ∀ k, lo ≤ k → k < hi → f k = true := by
  simp only [allInRange, List.all_eq_true, List.mem_range]
  constructor
  · intro h k h1 h2
    have := h (k - lo).toNat (by omega)
    rwa [show lo + ((k - lo).toNat : Int) = k by omega] at this
  · intro h k hk
    exact h _ (by omega) (by omega)

theorem getI_replicate {n v i : Int} (h0 : 0 ≤ i) (hi : i < n) : getI (List.replicate n.toNat v) i = v := by
  have h1 : ¬ i < 0 := by omega
  have h2 : i.toNat < n.toNat := by omega
  simp [getI, h1, List.getD, h2]

theorem allValid_elim {r : Option Sym} {k : Sym → List Ob} {st : Sym} (h : allValid (r.elim [] k)) (hr : r = some st) :
    allValid (k st) := by
  subst hr; exact h

theorem walk_sound {P : Prog} (hP : P.ok = true) {F : Fn} (hF : F.Ok P) {B : Nat}
    (hB : F.env.under B) {vs₀ : List Val} :
    ∀ (s : Stmt) {live : Var → Bool} {st : Sym} {α : Var → Val} {σ : Store} {Q : Store → Prop},
      s.ok P F.env (tys F.rets) = true → Rel F.env B (F.entry vs₀) st α σ → σ.wt F.env →
      allValid (s.walk P F B live st).1 →
      (∀ st' α' σ', (s.walk P F B live st).2 = some st' → Rel F.env B (F.entry vs₀) st' α' σ' → σ'.wt F.env →
        Later st α st' α' → Q σ') →
      wp P F.env (F.claim vs₀) s (fun rs => valsFit rs (tys F.rets) = true ∧ F.post vs₀ rs) Q σ := by
  intro s
  induction s with
  | skip => intro live st α σ Q _ hr hσ hv hk; exact hk st α σ rfl hr hσ (.refl rfl)
  | assign l x e =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
    simp only [Stmt.ok] at hs
    split at hs
    · next t ht =>
      obtain ⟨h1, h2, h3⟩ := AExp.sym_fits hr.look hσ hs hc
      refine ⟨_, h1, hk _ α _ rfl (Rel.set (hr.assume (condsHold_map.mp hc)) h2)
        (Store.wt_set hσ fun u hu => ?_) (.refl rfl)⟩
      rw [ht] at hu; cases hu; exact h3
    · simp at hs
  | assignB l x b =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hb := BExp.sym_sound hr.look hσ b hs.1 hc
    refine ⟨_, hb, ?_⟩
    simp only [Stmt.walk] at hk
    generalize hn : ((st.assumes (b.sym st.look).2).assume [(b.sym st.look).1]).fresh B = n at hk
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
    have hr3 := Rel.assume (st := { st.assumes (b.sym st.look).2 with next := n + 1 })
      ⟨hr2.look, hr2.hyps, hr2.entry⟩ (Φ := [.hasTy (.var n) (.int 0 1), .imp (b.sym st.look).1 (.cmp .eq (.var n) (.lit 1)),
        .imp (.not (b.sym st.look).1) (.cmp .eq (.var n) (.lit 0))]) (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [Form.eval, hval, hw', Cmp.eval, Val.toInt, Term.eval_lit] <;>
        cases w <;> simp [Val.hasTy, inRange])
    have hr4 := Rel.set hr3 (x := x) (t := .var n) rfl
    rw [hval] at hr4
    have hnext : st.next ≤ n := by
      rw [← hn]; simp only [Sym.fresh, Sym.assume, Sym.assumes]; omega
    refine hk _ _ _ rfl hr4 (Store.wt_set hσ fun u hu => ?_) ⟨Nat.le_succ_of_le hnext, fun m hm => by
      have : m ≠ n := Nat.ne_of_lt (Nat.lt_of_lt_of_le hm hnext)
      simp [Troth.put, this]⟩
    have h1 := hs.2
    rw [hu] at h1
    exact Ty.sub_sound h1 (by cases w <;> simp [Val.hasTy, inRange])
  | store l a i e =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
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
      simp only [Form.eval, Cmp.eval, Term.eval, Term.base_length] at hbnd
      simp only [h2, ← ea, hxs, Val.toInt, Val.toArr] at hbnd
      refine ⟨n, m, xs, h1, h4, hxs, by simpa [inBounds] using hbnd, ?_⟩
      have hr1 := Rel.set (hr.assume (condsHold_map.mp hc)) (x := a)
        (t := .upd (st.look a) (i.sym st.look).1 (e.sym st.look).1) (by
          simp [Term.closed, ka, h3, h5])
      simp only [Term.eval, h2, hm, ← ea, hxs, Val.toInt, Val.toArr] at hr1
      refine hk _ α _ rfl hr1 (Store.wt_set hσ fun u hu => ?_) (.refl rfl)
      rw [ha] at hu
      cases hu
      simp [Val.hasTy, setI_length, hxl, setI_range hxr hmr]
    · simp at hs
  | fill l a e i =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
    have hc' := condsHold_append.mp hc
    simp only [Stmt.ok] at hs
    split at hs
    · next lo hi ha =>
      simp only [Bool.and_eq_true] at hs
      obtain ⟨h1, h2, h3⟩ := AExp.sym_fits hr.look hσ hs.1 hc'.1
      obtain ⟨h4, h5, h6⟩ := AExp.sym_fits hr.look hσ hs.2 hc'.2
      obtain ⟨v, hv1, hvr⟩ := Val.int_of_hasTy h3
      obtain ⟨n, hn1, hnr⟩ := Val.int_of_hasTy h6
      refine ⟨v, n, by rw [h1, hv1], by rw [h4, hn1], ?_⟩
      have hr1 := hr.assume (condsHold_map.mp hc)
      have hwt : (σ.set a (.arr (List.replicate n.toNat v))).wt F.env := Store.wt_set hσ fun u hu => by
        rw [ha] at hu; cases hu; exact replicate_hasTy hnr hvr
      have hhas : F.env.has a = true := by simp [TyEnv.has, ha]
      obtain ⟨hB1, hB2⟩ := foldr_bound (B := B) (ts := [(e.sym st.look).1, (i.sym st.look).1])
      obtain ⟨α', hr2, hnx, hα⟩ := havoc_sound hB hB1 (withTys F.env [a])
        (σ := σ.set a (.arr (List.replicate n.toNat v))) (fun x hx hn => by
          rw [Store.get_set]
          split
          · next he => exact absurd (withTys_mem (by simp [he]) hx) hn
          · exact hr1.look x hx) hr1.hyps hr1.entry (fun d hd => hwt d.1 d.2 (withTys_get hd))
      have hkeep : ∀ t ∈ [(e.sym st.look).1, (i.sym st.look).1], t.eval α' [] = t.eval α [] := by
        intro t ht
        refine Term.eval_congr (S := below t.bound) (fun x hx => hα x ?_) t []
          (Term.vars_of_bound t (Nat.le_refl _))
        simp only [below, decide_eq_true_eq] at hx
        have h7 := hB2 t ht
        have h8 : ∀ (B' : Nat) (st' : Sym), B' ≤ st'.fresh B' := fun B' st' => by
          unfold Sym.fresh; omega
        exact Nat.lt_of_lt_of_le hx (Nat.le_trans h7 (h8 _ _))
      have he' := hkeep _ (List.mem_cons_self ..)
      have hi' := hkeep _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      obtain ⟨hcl, hlook⟩ := hr2.look a hhas
      rw [Store.get_set, ite_eq_left rfl] at hlook
      refine hk _ α' _ rfl (hr2.assume ?_) hwt ⟨hnx, fun m hm => hα m ?_⟩
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hnr
        rcases hp with rfl | rfl
        · have h9 : ((Val.arr (List.replicate n.toNat v)).toArr.length : Int) = n := by
            simp only [Val.toArr, List.length_replicate]; omega
          simp only [Form.eval, Cmp.eval, Term.eval, hi', hn1, decide_eq_true_eq]
          rw [hlook] at h9
          exact h9
        · simp only [Form.eval, Cmp.eval, Term.eval, hi', hn1]
          refine allInRange_iff.mpr fun x hx1 hx2 => ?_
          have h9 : getI (Val.arr (List.replicate n.toNat v)).toArr x = v := getI_replicate hx1 hx2
          rw [hlook] at h9
          refine decide_eq_true ?_
          rw [Term.eval_closed h2, he', hv1]
          refine Eq.trans ?_ h9
          exact congrArg (fun u : Val => getI u.toArr x) (Term.eval_closed hcl)
      · simp only [Sym.fresh, Sym.assume]; omega
    · simp at hs
  | seq s t ihs iht =>
    intro live st α σ Q hs hr hσ hv hk
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    simp only [Stmt.walk] at hv hk
    rcases h : s.walk P F B (fun x => live x || t.mentions x) st with ⟨os, _ | st1⟩ <;> rw [h] at hv hk
    · exact ihs hs.1 hr hσ (by rw [h]; exact hv) fun st' _ _ he => by rw [h] at he; cases he
    · simp only [allValid_append] at hv
      refine ihs hs.1 hr hσ (by rw [h]; exact hv.1) fun st' α' σ' he hr' hσ' hl => ?_
      rw [h] at he
      cases he
      exact iht hs.2 hr' hσ' hv.2 fun st'' α'' σ'' he hr'' hσ'' hl' => hk st'' α'' σ'' he hr'' hσ'' (hl.trans hl')
  | ite l b s t ihs iht =>
    intro live st α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv hk
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hc := obsOf_sound hr.hyps hv.1.1
    have hb := BExp.sym_sound hr.look hσ b hs.1.1 hc
    have hr0 : Rel F.env B (F.entry vs₀) (st.assumes (b.sym st.look).2) α σ := hr.assume (condsHold_map.mp hc)
    obtain ⟨hr1, hl1, hbh, hbc⟩ := hr0.reserve (b.sym st.look).1
    replace hl1 : Later st α ((st.assumes (b.sym st.look).2).reserve B (b.sym st.look).1) α := hl1
    generalize (st.assumes (b.sym st.look).2).reserve B (b.sym st.look).1 = st1 at *
    generalize (b.sym st.look).1 = c at *
    refine ⟨_, hb, fun h => ihs hs.1.2 (hr1.assume (Φ := [c]) (by simpa [holdAll] using h)) hσ hv.1.2 ?_, fun h => ?_⟩
    · intro s1 α' σ' he hr' hσ' hl
      replace hl : Later st1 α s1 α' := hl
      rw [he] at hk
      split at hk
      · next h1 h2 =>
        cases h1
        obtain ⟨α'', h3, h4⟩ := join_sound hB hr' hσ' (fun p hp => by rw [hl.eval (hbh p hp)]; exact hr1.hyps p hp)
          (Nat.le_trans hbc hl.1) (.inl ⟨rfl, by rw [hl.eval hbc]; exact h⟩)
        exact hk _ α'' σ' rfl h3 hσ' ((hl1.trans hl).trans h4)
      · next h1 _ => exact hk s1 α' σ' h1.symm hr' hσ' (hl1.trans hl)
      · next h1 => cases h1
    · have hr2 := hr1.assume (Φ := [.not c]) (by simpa [holdAll, Form.eval] using h)
      refine iht (α := α) hs.2 (by exact ⟨hr2.look, hr2.hyps, hr2.entry⟩) hσ hv.2 ?_
      intro t1 α' σ' he hr' hσ' hl
      replace hl : Later st1 α t1 α' := Later.trans ⟨Nat.le_max_left .., fun _ _ => rfl⟩ hl
      rw [he] at hk
      split at hk
      · next h1 h2 =>
        cases h2
        obtain ⟨α'', h3, h4⟩ := join_sound hB hr' hσ' (fun p hp => by rw [hl.eval (hbh p hp)]; exact hr1.hyps p hp)
          (Nat.le_trans hbc hl.1) (.inr ⟨rfl, by rw [hl.eval hbc]; exact h⟩)
        exact hk _ α'' σ' rfl h3 hσ' ((hl1.trans hl).trans h4)
      · next h1 => cases h1
      · exact hk t1 α' σ' rfl hr' hσ' (hl1.trans hl)
  | «while» l b inv dec s ih =>
    intro live st α σ Q hs hr hσ hv hk
    simp only [Stmt.walk, allValid_append] at hv
    obtain ⟨⟨hv1, hv2⟩, hv3⟩ := hv
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    have hinv : ∀ {st' α' σ'}, Rel F.env B (F.entry vs₀) st' α' σ' →
        (inv.subst st'.look).eval α' [] = inv.eval σ'.get [] :=
      fun h => scoped_subst h (fun _ h => h) hs.1.1.2
    -- A state at the head of the loop, after the condition has been evaluated.
    have head : ∀ σ', σ'.wt F.env → σ.agree s.mods σ' → inv.holds σ' → ∃ α',
        Rel F.env B (F.entry vs₀)
          (((st.havoc B (withTys F.env (dedup s.mods))).assume
            (inv.subst (st.havoc B (withTys F.env (dedup s.mods))).look).conjs).assumes
              (b.sym (st.havoc B (withTys F.env (dedup s.mods))).look).2) α' σ' ∧
        b.eval σ' = .ok ((b.sym (st.havoc B (withTys F.env (dedup s.mods))).look).1.eval α' []) ∧
        st.next ≤ (st.havoc B (withTys F.env (dedup s.mods))).next ∧
        ∀ m : Nat, m < st.next → α' m = α m := by
      intro σ' hσ' ha hi
      obtain ⟨α', hr1, hn, hα⟩ := havoc_sound hB (Nat.le_refl B) (withTys F.env (dedup s.mods))
        (σ := σ') (fun x hx hn => by
          rw [ha x fun hm => hn (withTys_mem (mem_dedup.mpr hm) hx)]
          exact hr.look x hx) hr.hyps hr.entry (fun d hd => hσ' d.1 d.2 (withTys_get hd))
      have hr2 := hr1.assume (Φ := (inv.subst (st.havoc B (withTys F.env (dedup s.mods))).look).conjs)
        (Form.conjs_eval.mpr (by rw [hinv hr1]; exact hi))
      have hc := obsOf_sound hr2.hyps hv2
      exact ⟨α', hr2.assume (condsHold_map.mp hc), BExp.sym_sound hr2.look hσ' b hs.1.1.1 hc, hn,
        fun m hm => hα m (by unfold Sym.fresh; omega)⟩
    refine ⟨?_, ?_, fun σ' hσ' ha hi => ?_⟩
    · have := clauses_eval.mp (obsOf_sound hr.hyps hv1)
      rwa [hinv hr] at this
    · -- A function that claims to return can't have a loop without a measure, if the loop is reached.
      intro hcl
      cases dec with
      | some t => rfl
      | none =>
        have hi := clauses_eval.mp (obsOf_sound hr.hyps hv1)
        rw [hinv hr] at hi
        obtain ⟨α', hr3, _⟩ := head σ hσ (fun _ _ => rfl) hi
        have hd : F.dec.isSome = true := by simpa [Fn.claim] using hcl
        simp only [hd, ite_true, allValid_append] at hv3
        have := hv3.1.1 _ (List.mem_singleton.mpr rfl) α' hr3.hyps
        simp [Form.eval] at this
    obtain ⟨α', hr3, hb, hn, hα⟩ := head σ' hσ' ha hi
    refine ⟨_, hb, fun h => ?_, fun h => hk _ α' σ' rfl (hr3.assume ?_) hσ' ⟨hn, hα⟩⟩
    · have hr4 := hr3.assume (Φ := [(b.sym (st.havoc B (withTys F.env (dedup s.mods))).look).1])
        (by simpa [holdAll] using h)
      cases dec with
      | none =>
        simp only [allValid_append] at hv3
        refine ih hs.2 hr4 hσ' hv3.1.2 fun st' α'' σ'' he hr' _ _ => ⟨?_, fun t ht => by cases ht⟩
        have := clauses_eval.mp (obsOf_sound hr'.hyps (allValid_elim hv3.2 he))
        rwa [hinv hr'] at this
      | some t =>
        simp only [allValid_append] at hv3
        have ht : t.scoped F.env = true := by simpa using hs.1.2
        have hpos := obsOf_sound hr4.hyps hv3.1.1 _ (List.mem_singleton.mpr rfl)
        have hpos' : 0 ≤ t.measure σ' := calc
          (0 : Int) ≤ _ := of_decide_eq_true hpos
          _ = _ := measure_subst hr4 ht
        refine ih (α := α') hs.2 ?_ hσ' hv3.1.2 ?_
        · exact ⟨hr4.look, hr4.hyps, hr4.entry⟩
        intro st' α'' σ'' he hr' _ hl
        have hc := condsHold_append.mp (obsOf_sound hr'.hyps (allValid_elim hv3.2 he))
        have hi' := clauses_eval.mp hc.1
        rw [hinv hr'] at hi'
        have hlt := hc.2 _ (List.mem_singleton.mpr rfl)
        -- The measure at the start keeps its value.
        have hsame := Term.eval_congr (α := α'') (β := α') (S := below _) (fun x hx => hl.2 x (by
            simp only [below, decide_eq_true_eq] at hx
            exact Nat.lt_of_lt_of_le hx (Nat.le_max_right _ _)))
          (t.subst _) [] (Term.vars_of_bound _ (Nat.le_refl _))
        simp only [Form.eval, Cmp.eval, decide_eq_true_eq, measure_subst hr' ht] at hlt
        rw [hsame] at hlt
        have hlt' : t.measure σ'' < t.measure σ' := calc
          _ < _ := hlt
          _ = _ := measure_subst hr4 ht
        exact ⟨hi', fun u hu => by cases hu; exact ⟨hpos', hlt'⟩⟩
    · have h' : (!(b.sym (st.havoc B (withTys F.env (dedup s.mods))).look).1.eval α' []) = true := by
        simpa using h
      intro p hp
      cases List.mem_singleton.mp hp
      exact h'
  | assert l b =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
    have hc' := condsHold_append.mp hc
    have hb := BExp.sym_sound hr.look hσ b hs hc'.1
    have h := hc'.2 _ (List.mem_singleton.mpr rfl)
    simp only at h
    rw [h] at hb
    exact ⟨hb, hk _ α σ rfl (hr.assume (condsHold_map.mp hc)) hσ (.refl rfl)⟩
  | prove l p =>
    intro live st α σ Q hs hr hσ hv hk
    have hc := obsOf_sound hr.hyps hv
    have hp := clauses_eval.mp hc
    rw [scoped_subst hr (fun _ h => h) hs] at hp
    exact ⟨hp, hk _ α σ rfl (hr.assume (condsHold_map.mp hc)) hσ (.refl rfl)⟩
  | call l xs f args =>
    intro live st α σ Q hs hr hσ hv hk
    simp only [Stmt.ok] at hs
    split at hs
    · next fd hfd =>
      simp only [Bool.and_eq_true] at hs
      have hfok := Fn.ok_iff (List.all_eq_true.mp hP fd (List.mem_of_getElem? hfd))
      simp only [Stmt.walk, hfd] at hv hk
      have hc := obsOf_sound hr.hyps hv
      have hcl := (condsHold_append.mp hc).2
      have hc' := condsHold_append.mp (condsHold_append.mp hc).1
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
      refine ⟨_, fd, h1, hfd, ?_, ?_, fun rs hrs hpost => ?_⟩
      · have hscope := hfok.req
        simp only [Form.scoped, Bool.and_eq_true] at hscope
        have := hpar α (fun _ _ => rfl)
        rw [Form.eval_subst (S := TyEnv.has fd.params) (fun x hx => this x (has_iff.mp hx)) fd.req []
          hscope.1.1] at hreq
        exact hreq
      · intro r m hrm
        simp only [Fn.claim, Option.map_eq_some_iff, Prod.mk.injEq] at hrm
        obtain ⟨⟨r₀, t⟩, hd, rfl, rfl⟩ := hrm
        simp only [callClaim, hd] at hcl
        have ht := hF.dec _ hd
        simp only [Term.scoped, Bool.and_eq_true] at ht
        have ht' : (t.eval α []).toInt = t.measure (F.entry vs₀) := by
          rw [Term.measure, Term.eval_congr (S := TyEnv.has F.params) (fun x hx => hr.entry x (hB x ?_))
            t [] ht.1.1]
          rw [Fn.env, has_append, hx, Bool.true_or]
        split at hcl
        · have := hcl _ (List.mem_singleton.mpr rfl)
          simp [Form.eval] at this
        · next r' t' hfdec =>
          refine ⟨r', _, by simp only [Fn.claim, hfdec, Option.map_some]; rfl, ?_⟩
          split at hcl
          · next h => exact .inl h
          · split at hcl
            · next h =>
              have h5 := hcl _ (List.mem_singleton.mpr rfl)
              have hs' := hfok.dec _ hfdec
              simp only [Term.scoped, Bool.and_eq_true] at hs'
              simp only [Form.eval, Cmp.eval, Term.eval_lit, Bool.and_eq_true, decide_eq_true_eq, ht',
                Term.eval_subst (S := TyEnv.has fd.params)
                  (fun x hx => hpar α (fun _ _ => rfl) x (has_iff.mp hx)) t' [] hs'.1.1] at h5
              exact .inr ⟨h, h5⟩
            · have := hcl _ (List.mem_singleton.mpr rfl)
              simp [Form.eval] at this
      · obtain ⟨hdx, hhas⟩ := retsFit_distinct hs.2
        have hrl : xs.length = rs.length := by rw [retsFit_length hs.2, valsFit_length hrs]
        have hr1 := hr.assume (condsHold_map.mp hc)
        obtain ⟨hB1, hB2⟩ := foldr_bound (B := B) (ts := (symArgs st.look args).1)
        obtain ⟨α', hr2, hnx, hα⟩ := havoc_sound hB hB1 (xs.zip (tys fd.rets)) (σ := σ.setMany xs rs)
          (fun x hx hn => by
            rw [List.map_fst_zip (Nat.le_of_eq (retsFit_length hs.2))] at hn
            rw [Store.get_setMany_of_not_mem hn]
            exact hr1.look x hx) hr1.hyps hr1.entry (setMany_typed hdx (retsFit_length hs.2) hrs)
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
            (fd.req.subst (bindT (names fd.params) (symArgs st.look args).1 fun _ => .lit 0)) ++
            callClaim F fd (bindT (names fd.params) (symArgs st.look args).1 fun _ => .lit 0))).havoc
            ((symArgs st.look args).1.foldr (fun t n => max t.bound n) B) (xs.zip (tys fd.rets))).look).map
            (·.eval α' []) = rs := by
          rw [List.map_map, ← setMany_read (σ := σ) hdx hrl]
          exact List.map_congr_left fun x hx => ((hr2.look x (hhas x hx)).2).symm
        refine hk _ α' _ rfl (hr2.assume (Form.conjs_eval.mpr ?_)) (Store.wt_setMany hσ hs.2 hrs)
          ⟨hnx, fun m hm => hα m ?_⟩
        rotate_left
        · simp only [Sym.fresh, Sym.assume]; omega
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
    intro live st α σ Q hs hr hσ hv hk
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
  let r := f.body.walk P f f.base (fun _ => false) ⟨[], f.initHyps, 0⟩
  r.1 ++ r.2.elim [] fun st => [⟨0, "no-return", st.vars, st.hyps, .lit false⟩]

theorem Fn.obs_sound {P : Prog} (hP : P.ok = true) {f : Fn} (hf : f ∈ P)
    (h : allValid (f.obs P)) : f.verified P := by
  intro vs hv hreq
  have hfok := Fn.ok_iff (List.all_eq_true.mp hP f hf)
  have hwt := Fn.entry_wt hfok hv
  simp only [Fn.obs, allValid_append] at h
  refine walk_sound hP hfok (under_base f.env) f.body hfok.body (α := (f.entry vs).get)
    ⟨fun x _ => ⟨rfl, rfl⟩, ?_, fun _ _ => rfl⟩ hwt h.1 ?_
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
  · intro st' α' σ' he hr _ _
    have := allValid_elim h.2 he _ (List.mem_singleton.mpr rfl) α' hr.hyps
    simp [Form.eval] at this

end Troth
