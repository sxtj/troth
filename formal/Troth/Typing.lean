import Troth.Semantics

/-!
# Troth Core: static rules and type safety

`Prog.ok` is the type checker. `type_safety` says that a type-checked program never reaches
the fault `stuck`, whether or not anything has been verified about it.
-/

namespace Troth

abbrev TyEnv := List (Var × Ty)

def TyEnv.get : TyEnv → Var → Option Ty
  | [], _ => none
  | (y, t) :: r, x => if x = y then some t else TyEnv.get r x

def Ty.sub : Ty → Ty → Bool
  | .int lo hi, .int lo' hi' => decide (lo' ≤ lo) && decide (hi ≤ hi')
  | s, t => decide (s = t)

def AExp.ty (Γ : TyEnv) : AExp → Option Ty
  | .lit n => some (.int n n)
  | .var x => Γ.get x
  | .bin _ lo hi a b =>
    match a.ty Γ, b.ty Γ with
    | some (.int _ _), some (.int _ _) => some (.int lo hi)
    | _, _ => none
  | .cast lo hi a =>
    match a.ty Γ with
    | some (.int _ _) => some (.int lo hi)
    | _ => none
  | .len a =>
    match a.ty Γ with
    | some (.arr _ _) => some (.int 0 maxLen)
    | _ => none
  | .idx a i =>
    match a.ty Γ, i.ty Γ with
    | some (.arr lo hi), some (.int _ _) => some (.int lo hi)
    | _, _ => none

def AExp.isInt (Γ : TyEnv) (e : AExp) : Bool :=
  match e.ty Γ with
  | some (.int _ _) => true
  | _ => false

def AExp.fits (Γ : TyEnv) (e : AExp) (t : Ty) : Bool :=
  match e.ty Γ with
  | some s => s.sub t
  | none => false

def BExp.ok (Γ : TyEnv) : BExp → Bool
  | .lit _ => true
  | .var x => AExp.isInt Γ (.var x)
  | .cmp _ a b => a.isInt Γ && b.isInt Γ
  | .not a => a.ok Γ
  | .and a b => a.ok Γ && b.ok Γ
  | .or a b => a.ok Γ && b.ok Γ

/-- Every free variable satisfies `S`. -/
def Term.vars (S : Var → Bool) : Term → Bool
  | .lit _ | .bvar _ => true
  | .var x => S x
  | .bin _ a b => a.vars S && b.vars S
  | .len a => a.vars S
  | .sel a i => a.vars S && i.vars S
  | .upd a i v => a.vars S && i.vars S && v.vars S

def Form.vars (S : Var → Bool) : Form → Bool
  | .lit _ => true
  | .cmp _ a b | .aeq a b => a.vars S && b.vars S
  | .perm as bs => as.all (·.vars S) && bs.all (·.vars S)
  | .hasTy t _ => t.vars S
  | .not p => p.vars S
  | .and p q | .or p q | .imp p q => p.vars S && q.vars S
  | .all lo hi p => lo.vars S && hi.vars S && p.vars S

/-- Every bound variable is below `d`, the number of enclosing quantifiers. -/
def Term.closed (d : Nat) : Term → Bool
  | .lit _ | .var _ => true
  | .bvar i => decide (i < d)
  | .bin _ a b => a.closed d && b.closed d
  | .len a => a.closed d
  | .sel a i => a.closed d && i.closed d
  | .upd a i v => a.closed d && i.closed d && v.closed d

def Form.closed (d : Nat) : Form → Bool
  | .lit _ => true
  | .cmp _ a b | .aeq a b => a.closed d && b.closed d
  | .perm as bs => as.all (·.closed d) && bs.all (·.closed d)
  | .hasTy t _ => t.closed d
  | .not p => p.closed d
  | .and p q | .or p q | .imp p q => p.closed d && q.closed d
  | .all lo hi p => lo.closed d && hi.closed d && p.closed (d + 1)

def TyEnv.has (Γ : TyEnv) (x : Var) : Bool := (Γ.get x).isSome

/-- The term is an array (`arr`) or an integer (`!arr`), and so are its parts where they must be. An array
that is used as an integer would count as 0, so a contract could compare nothing without a warning. -/
def Term.sort (Γ : TyEnv) (arr : Bool) : Term → Bool
  | .lit _ | .bvar _ => !arr
  | .var x =>
    match Γ.get x with
    | some (.arr _ _) => arr
    | some (.int _ _) => !arr
    | none => false
  | .bin _ a b => !arr && a.sort Γ false && b.sort Γ false
  | .len a => !arr && a.sort Γ true
  | .sel a i => !arr && a.sort Γ true && i.sort Γ false
  | .upd a i v => arr && a.sort Γ true && i.sort Γ false && v.sort Γ false

def Form.sorts (Γ : TyEnv) : Form → Bool
  | .lit _ => true
  | .cmp _ a b => a.sort Γ false && b.sort Γ false
  | .aeq a b => a.sort Γ true && b.sort Γ true
  | .perm as bs => as.all (·.sort Γ true) && bs.all (·.sort Γ true)
  | .hasTy t (.int _ _) => t.sort Γ false
  | .hasTy t (.arr _ _) => t.sort Γ true
  | .not p => p.sorts Γ
  | .and p q | .or p q | .imp p q => p.sorts Γ && q.sorts Γ
  | .all lo hi p => lo.sort Γ false && hi.sort Γ false && p.sorts Γ

def Form.scoped (Γ : TyEnv) (p : Form) : Bool := p.vars Γ.has && p.closed 0 && p.sorts Γ
def Term.scoped (Γ : TyEnv) (t : Term) : Bool := t.vars Γ.has && t.closed 0 && t.sort Γ false

def argsFit (Γ : TyEnv) : List AExp → List Ty → Bool
  | [], [] => true
  | e :: es, t :: ts => e.fits Γ t && argsFit Γ es ts
  | _, _ => false

/-- Results of types `ts` can be assigned to `xs`. -/
def retsFit (Γ : TyEnv) : List Var → List Ty → Bool
  | [], [] => true
  | x :: xs, t :: ts =>
    (match Γ.get x with | some u => t.sub u | none => false) && !xs.contains x && retsFit Γ xs ts
  | _, _ => false

def tys (Γ : TyEnv) : List Ty := Γ.map (·.2)
def names (Γ : TyEnv) : List Var := Γ.map (·.1)

def Stmt.ok (P : Prog) (Γ : TyEnv) (rets : List Ty) : Stmt → Bool
  | .skip => true
  | .assign _ x e =>
    match Γ.get x with
    | some t => e.fits Γ t
    | none => false
  | .assignB _ x b =>
    b.ok Γ && (match Γ.get x with | some t => (Ty.int 0 1).sub t | none => false)
  | .store _ a i e =>
    match Γ.get a with
    | some (.arr lo hi) => i.isInt Γ && e.fits Γ (.int lo hi)
    | _ => false
  | .fill _ a e n =>
    match Γ.get a with
    | some (.arr lo hi) => e.fits Γ (.int lo hi) && n.fits Γ (.int 0 maxLen)
    | _ => false
  | .seq s t => s.ok P Γ rets && t.ok P Γ rets
  | .ite _ b s t => b.ok Γ && s.ok P Γ rets && t.ok P Γ rets
  | .while _ b inv dec s => b.ok Γ && inv.scoped Γ && dec.all (Term.scoped Γ) && s.ok P Γ rets
  | .assert _ b => b.ok Γ
  | .prove _ p => p.scoped Γ
  | .call _ xs f args =>
    match P[f]? with
    | some fd => argsFit Γ args (tys fd.params) && retsFit Γ xs (tys fd.rets)
    | none => false
  | .ret _ es => argsFit Γ es rets

def distinct : List Var → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

def Fn.env (f : Fn) : TyEnv := f.params ++ f.locals

def Fn.ok (P : Prog) (f : Fn) : Bool :=
  distinct (names f.env) && distinct (names f.rets)
    && (names f.rets).all (fun r => !(names f.params).contains r)
    && f.locals.all (fun d => d.2.default.hasTy d.2)
    && f.req.scoped f.params && f.ens.scoped (f.params ++ f.rets)
    && f.dec.all (fun d => d.2.scoped f.params)
    && f.body.ok P f.env (tys f.rets)

def Prog.ok (P : Prog) : Bool := P.all (Fn.ok P)

def valsFit : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.hasTy t && valsFit vs ts
  | _, _ => false

/-! ## Stores -/

theorem Store.get_set (σ : Store) (x y : Var) (v : Val) :
    (σ.set x v).get y = if y = x then v else σ.get y := by
  induction σ with
  | nil => simp only [Store.set, Store.get]
  | cons p r ih =>
    obtain ⟨z, w⟩ := p
    simp only [Store.set]
    by_cases h : x = z
    · subst h; simp only [ite_true, Store.get]; split <;> rfl
    · simp only [h, ite_false, Store.get, ih]
      by_cases h1 : y = z
      · subst h1; simp [Ne.symm h]
      · simp [h1]

def Store.wt (Γ : TyEnv) (σ : Store) : Prop :=
  ∀ x t, Γ.get x = some t → (σ.get x).hasTy t = true

theorem Ty.sub_sound {s t : Ty} {v : Val} (h : s.sub t = true) (hv : v.hasTy s = true) :
    v.hasTy t = true := by
  cases s <;> cases t <;> cases v <;>
    simp_all [Ty.sub, Val.hasTy, inRange] <;> omega

theorem Store.wt_set {Γ : TyEnv} {σ : Store} {x : Var} {v : Val} (h : σ.wt Γ)
    (hv : ∀ t, Γ.get x = some t → v.hasTy t = true) : (σ.set x v).wt Γ := by
  intro y t hy
  rw [Store.get_set]
  split
  · subst_vars; exact hv t hy
  · exact h y t hy

/-! ## Expressions -/

/-- The outcome of evaluating a well-typed expression. -/
def Res.typed (r : Res Val) (t : Ty) : Prop :=
  (∃ v, r = .ok v ∧ v.hasTy t = true) ∨ (∃ f, r = .error f ∧ f ≠ .stuck)

theorem Val.int_of_hasTy {v : Val} {lo hi : Int} (h : v.hasTy (.int lo hi) = true) :
    ∃ n, v = .int n ∧ inRange lo hi n = true := by
  cases v <;> simp_all [Val.hasTy]

theorem Val.arr_of_hasTy {v : Val} {lo hi : Int} (h : v.hasTy (.arr lo hi) = true) :
    ∃ xs, v = .arr xs ∧ xs.length ≤ maxLen ∧ xs.all (inRange lo hi) = true := by
  cases v <;> simp_all [Val.hasTy]

theorem getI_range {xs : List Int} {lo hi i : Int} (h : xs.all (inRange lo hi) = true)
    (hb : inBounds xs i = true) : inRange lo hi (getI xs i) = true := by
  simp only [inBounds, Bool.and_eq_true, decide_eq_true_eq] at hb
  have h1 : ¬ i < 0 := by omega
  have h2 : i.toNat < xs.length := by omega
  simp only [getI, h1, ite_false, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
    Option.getD_some]
  exact List.all_eq_true.mp h _ (List.getElem_mem h2)

theorem replicate_hasTy {n v lo hi : Int} (hn : inRange 0 maxLen n = true)
    (hv : inRange lo hi v = true) : (Val.arr (List.replicate n.toNat v)).hasTy (.arr lo hi) = true := by
  simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at hn
  simp only [Val.hasTy, List.length_replicate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨by omega, fun x hx => by rw [List.eq_of_mem_replicate hx]; exact hv⟩

theorem setI_length (xs : List Int) (i v : Int) : (setI xs i v).length = xs.length := by
  unfold setI; split <;> simp

theorem setI_range {xs : List Int} {lo hi i v : Int} (h : xs.all (inRange lo hi) = true)
    (hv : inRange lo hi v = true) : (setI xs i v).all (inRange lo hi) = true := by
  unfold setI
  split
  · exact h
  · rw [List.all_eq_true] at *
    intro y hy
    rcases List.mem_or_eq_of_mem_set hy with h1 | h1
    · exact h y h1
    · subst h1; exact hv

theorem AExp.eval_typed {Γ : TyEnv} {σ : Store} (hσ : σ.wt Γ) :
    ∀ (e : AExp) (t : Ty), e.ty Γ = some t → Res.typed (e.eval σ) t := by
  intro e
  induction e with
  | lit n =>
    intro t h
    simp only [AExp.ty, Option.some.injEq] at h
    subst h
    exact .inl ⟨_, rfl, by simp [Val.hasTy, inRange]⟩
  | var x => intro t h; exact .inl ⟨_, rfl, hσ x t h⟩
  | bin op lo hi a b iha ihb =>
    intro t h
    simp only [AExp.ty] at h
    split at h
    · next la ha lb hb h1 h2 =>
      simp only [Option.some.injEq] at h
      subst h
      rcases iha _ h1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
      · obtain ⟨m, rfl, _⟩ := Val.int_of_hasTy tv
        rcases ihb _ h2 with ⟨w, hw, tw⟩ | ⟨f, hf, nf⟩
        · obtain ⟨n, rfl, _⟩ := Val.int_of_hasTy tw
          simp only [AExp.eval, hv, hw, Res.int, bind, Except.bind]
          split
          · exact .inr ⟨_, rfl, by simp⟩
          · split
            · exact .inr ⟨_, rfl, by simp⟩
            · split
              · next h => exact .inl ⟨_, rfl, by simpa [Val.hasTy] using h⟩
              · exact .inr ⟨_, rfl, by simp⟩
        · exact .inr ⟨f, by simp [AExp.eval, hv, hf, Res.int, bind, Except.bind], nf⟩
      · exact .inr ⟨f, by simp [AExp.eval, hf, Res.int, bind, Except.bind], nf⟩
    · simp at h
  | cast lo hi a iha =>
    intro t h
    simp only [AExp.ty] at h
    split at h
    · next la ha h1 =>
      simp only [Option.some.injEq] at h
      subst h
      rcases iha _ h1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
      · obtain ⟨m, rfl, _⟩ := Val.int_of_hasTy tv
        simp only [AExp.eval, hv, Res.int, bind, Except.bind]
        split
        · next h => exact .inl ⟨_, rfl, by simpa [Val.hasTy] using h⟩
        · exact .inr ⟨_, rfl, by simp⟩
      · exact .inr ⟨f, by simp [AExp.eval, hf, Res.int, bind, Except.bind], nf⟩
    · simp at h
  | len a iha =>
    intro t h
    simp only [AExp.ty] at h
    split at h
    · next lo hi h1 =>
      simp only [Option.some.injEq] at h
      subst h
      rcases iha _ h1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
      · obtain ⟨xs, rfl, hl, _⟩ := Val.arr_of_hasTy tv
        refine .inl ⟨.int xs.length, by simp [AExp.eval, hv, Res.arr, bind, Except.bind], ?_⟩
        simp only [Val.hasTy, inRange, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · exact .inr ⟨f, by simp [AExp.eval, hf, Res.arr, bind, Except.bind], nf⟩
    · simp at h
  | idx a i iha ihi =>
    intro t h
    simp only [AExp.ty] at h
    split at h
    · next lo hi li hi' h1 h2 =>
      simp only [Option.some.injEq] at h
      subst h
      rcases iha _ h1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
      · obtain ⟨xs, rfl, _, hx⟩ := Val.arr_of_hasTy tv
        rcases ihi _ h2 with ⟨w, hw, tw⟩ | ⟨f, hf, nf⟩
        · obtain ⟨n, rfl, _⟩ := Val.int_of_hasTy tw
          simp only [AExp.eval, hv, hw, Res.int, Res.arr, bind, Except.bind]
          split
          · next hb => exact .inl ⟨_, rfl, by simpa [Val.hasTy] using getI_range hx hb⟩
          · exact .inr ⟨_, rfl, by simp⟩
        · exact .inr ⟨f, by simp [AExp.eval, hv, hf, Res.int, Res.arr, bind, Except.bind], nf⟩
      · exact .inr ⟨f, by simp [AExp.eval, hf, Res.arr, bind, Except.bind], nf⟩
    · simp at h

theorem AExp.eval_int {Γ : TyEnv} {σ : Store} (hσ : σ.wt Γ) {e : AExp} (h : e.isInt Γ = true) :
    (∃ n, e.eval σ = .ok (.int n)) ∨ (∃ f, e.eval σ = .error f ∧ f ≠ .stuck) := by
  unfold AExp.isInt at h
  split at h
  · next lo hi ht =>
    rcases AExp.eval_typed hσ e _ ht with ⟨v, hv, tv⟩ | h
    · obtain ⟨n, rfl, _⟩ := Val.int_of_hasTy tv
      exact .inl ⟨n, hv⟩
    · exact .inr h
  · simp at h

theorem AExp.eval_fits {Γ : TyEnv} {σ : Store} (hσ : σ.wt Γ) {e : AExp} {t : Ty}
    (h : e.fits Γ t = true) : Res.typed (e.eval σ) t := by
  unfold AExp.fits at h
  split at h
  · next s hs =>
    rcases AExp.eval_typed hσ e _ hs with ⟨v, hv, tv⟩ | h'
    · exact .inl ⟨v, hv, Ty.sub_sound h tv⟩
    · exact .inr h'
  · simp at h

theorem BExp.eval_ok {Γ : TyEnv} {σ : Store} (hσ : σ.wt Γ) :
    ∀ b : BExp, b.ok Γ = true →
      (∃ v, b.eval σ = .ok v) ∨ (∃ f, b.eval σ = .error f ∧ f ≠ .stuck) := by
  intro b
  induction b with
  | lit b => intro _; exact .inl ⟨b, rfl⟩
  | var x =>
    intro h
    rcases AExp.eval_int hσ h with ⟨n, hn⟩ | ⟨f, hf, _⟩
    · simp only [AExp.eval, Except.ok.injEq] at hn
      exact .inl ⟨n != 0, by simp [BExp.eval, hn, Res.int, bind, Except.bind]⟩
    · simp [AExp.eval] at hf
  | cmp c a b =>
    intro h
    simp only [BExp.ok, Bool.and_eq_true] at h
    rcases AExp.eval_int hσ h.1 with ⟨m, hm⟩ | ⟨f, hf, nf⟩
    · rcases AExp.eval_int hσ h.2 with ⟨n, hn⟩ | ⟨f, hf, nf⟩
      · exact .inl ⟨c.eval m n, by simp [BExp.eval, hm, hn, Res.int, bind, Except.bind]⟩
      · exact .inr ⟨f, by simp [BExp.eval, hm, hf, Res.int, bind, Except.bind], nf⟩
    · exact .inr ⟨f, by simp [BExp.eval, hf, Res.int, bind, Except.bind], nf⟩
  | not a ih =>
    intro h
    rcases ih h with ⟨v, hv⟩ | ⟨f, hf, nf⟩
    · exact .inl ⟨!v, by simp [BExp.eval, hv, bind, Except.bind]⟩
    · exact .inr ⟨f, by simp [BExp.eval, hf, bind, Except.bind], nf⟩
  | and a b iha ihb =>
    intro h
    simp only [BExp.ok, Bool.and_eq_true] at h
    rcases iha h.1 with ⟨v, hv⟩ | ⟨f, hf, nf⟩
    · cases v
      · exact .inl ⟨false, by simp [BExp.eval, hv, bind, Except.bind]⟩
      · simpa [BExp.eval, hv, bind, Except.bind] using ihb h.2
    · exact .inr ⟨f, by simp [BExp.eval, hf, bind, Except.bind], nf⟩
  | or a b iha ihb =>
    intro h
    simp only [BExp.ok, Bool.and_eq_true] at h
    rcases iha h.1 with ⟨v, hv⟩ | ⟨f, hf, nf⟩
    · cases v
      · simpa [BExp.eval, hv, bind, Except.bind] using ihb h.2
      · exact .inl ⟨true, by simp [BExp.eval, hv, bind, Except.bind]⟩
    · exact .inr ⟨f, by simp [BExp.eval, hf, bind, Except.bind], nf⟩

theorem evalArgs_typed {Γ : TyEnv} {σ : Store} (hσ : σ.wt Γ) :
    ∀ (es : List AExp) (ts : List Ty), argsFit Γ es ts = true →
      (∃ vs, evalArgs σ es = .ok vs ∧ valsFit vs ts = true) ∨
      (∃ f, evalArgs σ es = .error f ∧ f ≠ .stuck)
  | [], [], _ => .inl ⟨[], rfl, rfl⟩
  | e :: es, t :: ts, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    rcases AExp.eval_fits hσ h.1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
    · rcases evalArgs_typed hσ es ts h.2 with ⟨vs, hvs, tvs⟩ | ⟨f, hf, nf⟩
      · exact .inl ⟨v :: vs, by simp [evalArgs, hv, hvs, bind, Except.bind], by simp [valsFit, tv, tvs]⟩
      · exact .inr ⟨f, by simp [evalArgs, hv, hf, bind, Except.bind], nf⟩
    · exact .inr ⟨f, by simp [evalArgs, hf, bind, Except.bind], nf⟩
  | [], _ :: _, h => by simp [argsFit] at h
  | _ :: _, [], h => by simp [argsFit] at h

theorem valsFit_length : ∀ {vs : List Val} {ts : List Ty}, valsFit vs ts = true → vs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [valsFit, Bool.and_eq_true] at h
    simp [valsFit_length h.2]
  | [], _ :: _, h => by simp [valsFit] at h
  | _ :: _, [], h => by simp [valsFit] at h

theorem retsFit_length {Γ : TyEnv} : ∀ {xs : List Var} {ts : List Ty},
    retsFit Γ xs ts = true → xs.length = ts.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [retsFit, Bool.and_eq_true] at h
    simp [retsFit_length h.2]
  | [], _ :: _, h => by simp [retsFit] at h
  | _ :: _, [], h => by simp [retsFit] at h

/-! ## Assigning several variables -/

theorem Store.wt_setMany {Γ : TyEnv} : ∀ {xs : List Var} {ts : List Ty} {vs : List Val} {σ : Store},
    σ.wt Γ → retsFit Γ xs ts = true → valsFit vs ts = true → (σ.setMany xs vs).wt Γ
  | [], _, _, _, h, _, _ => by simpa [Store.setMany] using h
  | x :: xs, t :: ts, v :: vs, σ, h, hr, hv => by
    simp only [retsFit, valsFit, Bool.and_eq_true] at hr hv
    rw [Store.setMany]
    refine Store.wt_setMany (Store.wt_set h ?_) hr.2 hv.2
    intro u hu
    have h1 := hr.1.1
    rw [hu] at h1
    exact Ty.sub_sound h1 hv.1
  | _ :: _, [], _, _, _, hr, _ => by simp [retsFit] at hr
  | _ :: _, _ :: _, [], _, _, _, hv => by simp [valsFit] at hv

theorem Store.get_setMany_of_not_mem : ∀ {xs : List Var} {vs : List Val} {σ : Store} {y : Var},
    y ∉ xs → (σ.setMany xs vs).get y = σ.get y
  | [], _, _, _, _ => by simp [Store.setMany]
  | _ :: _, [], _, _, _ => by simp [Store.setMany]
  | x :: xs, v :: vs, σ, y, h => by
    simp only [List.mem_cons, not_or] at h
    rw [Store.setMany, Store.get_setMany_of_not_mem h.2, Store.get_set, ite_eq_right h.1]

theorem TyEnv.get_none {Γ : TyEnv} {x : Var} : Γ.get x = none ↔ x ∉ names Γ := by
  induction Γ with
  | nil => simp [TyEnv.get, names]
  | cons p r ih =>
    obtain ⟨y, t⟩ := p
    simp only [TyEnv.get, names, List.map_cons, List.mem_cons, not_or] at *
    split
    · next h => simp [h]
    · next h => simp [h, ih]

theorem Store.get_setMany_env : ∀ {Δ : TyEnv} {vs : List Val} {σ : Store} {x : Var} {t : Ty},
    distinct (names Δ) = true → valsFit vs (tys Δ) = true → Δ.get x = some t →
    ((σ.setMany (names Δ) vs).get x).hasTy t = true
  | (y, u) :: Δ, v :: vs, σ, x, t, hd, hv, hx => by
    simp only [names, tys, List.map_cons, distinct, valsFit, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at hd hv
    simp only [TyEnv.get] at hx
    simp only [names, List.map_cons, Store.setMany]
    split at hx
    · next h =>
      subst h
      rw [Store.get_setMany_of_not_mem hd.1, Store.get_set, ite_eq_left rfl]
      simp only [Option.some.injEq] at hx
      subst hx
      exact hv.1
    · exact Store.get_setMany_env hd.2 hv.2 hx
  | [], _, _, _, _, _, _, hx => by simp [TyEnv.get] at hx
  | _ :: _, [], _, _, _, _, hv, _ => by simp [valsFit, tys] at hv

theorem TyEnv.get_append {Γ Δ : TyEnv} {x : Var} :
    TyEnv.get (Γ ++ Δ) x = (Γ.get x).or (Δ.get x) := by
  induction Γ with
  | nil => simp [TyEnv.get]
  | cons p r ih =>
    obtain ⟨y, t⟩ := p
    simp only [List.cons_append, TyEnv.get]
    split <;> simp [ih]

theorem distinct_append {xs ys : List Var} (h : distinct (xs ++ ys) = true) :
    distinct xs = true ∧ distinct ys = true := by
  induction xs with
  | nil => exact ⟨rfl, h⟩
  | cons x xs ih =>
    simp only [List.cons_append, distinct, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at h ⊢
    exact ⟨⟨h.1.1, (ih h.2).1⟩, (ih h.2).2⟩

structure Fn.Ok (P : Prog) (f : Fn) : Prop where
  names : distinct (names f.env) = true
  rets : distinct (Troth.names f.rets) = true
  apart : ∀ r ∈ Troth.names f.rets, r ∉ Troth.names f.params
  defaults : ∀ d ∈ f.locals, d.2.default.hasTy d.2 = true
  req : f.req.scoped f.params = true
  ens : f.ens.scoped (f.params ++ f.rets) = true
  dec : ∀ d, f.dec = some d → d.2.scoped f.params = true
  body : f.body.ok P f.env (tys f.rets) = true

theorem Fn.ok_iff {P : Prog} {f : Fn} (h : f.ok P = true) : f.Ok P := by
  simp only [Fn.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at h
  refine ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, ?_, h.2⟩
  intro d hd
  have := h.1.2
  rwa [hd] at this

theorem valsFit_defaults : ∀ {Δ : TyEnv}, (∀ d ∈ Δ, d.2.default.hasTy d.2 = true) →
    valsFit (Δ.map (·.2.default)) (tys Δ) = true
  | [], _ => rfl
  | d :: Δ, h => by
    simp only [List.map_cons, tys, valsFit, Bool.and_eq_true]
    exact ⟨h d (by simp), valsFit_defaults fun e he => h e (by simp [he])⟩

theorem Fn.entry_wt {P : Prog} {f : Fn} {vs : List Val} (h : f.Ok P)
    (hv : valsFit vs (tys f.params) = true) : (f.entry vs).wt f.env := by
  have hd := h.names
  simp only [Fn.env, Troth.names, List.map_append] at hd
  have hd := distinct_append hd
  intro x t hx
  rw [Fn.env, TyEnv.get_append] at hx
  unfold Fn.entry
  cases hp : TyEnv.get f.params x with
  | some u =>
    simp only [hp, Option.some_or, Option.some.injEq] at hx
    subst hx
    exact Store.get_setMany_env hd.1 hv hp
  | none =>
    simp only [hp, Option.none_or] at hx
    rw [Store.get_setMany_of_not_mem (by exact TyEnv.get_none.mp hp)]
    exact Store.get_setMany_env hd.2 (valsFit_defaults h.defaults) hx

/-! ## Type safety -/

/-- `k` can receive a store typed by `Γ` and results of types `R`; the whole run returns `R₀`. -/
def Kont.typed (P : Prog) (R₀ : List Ty) : Kont → TyEnv → List Ty → Prop
  | .stop, _, R => R = R₀
  | .seq s k, Γ, R => s.ok P Γ R = true ∧ Kont.typed P R₀ k Γ R
  | .frame xs σ k, _, R =>
    ∃ Γ' R', σ.wt Γ' ∧ retsFit Γ' xs R = true ∧ Kont.typed P R₀ k Γ' R'

def Config.typed (P : Prog) (R₀ : List Ty) : Config → Prop
  | .run s k σ => ∃ Γ R, s.ok P Γ R = true ∧ σ.wt Γ ∧ k.typed P R₀ Γ R
  | .done vs => valsFit vs R₀ = true
  | .fault f => f ≠ .stuck

theorem unwind_typed {P : Prog} {R₀ : List Ty} {vs : List Val} :
    ∀ {k : Kont} {Γ : TyEnv} {R : List Ty}, k.typed P R₀ Γ R → valsFit vs R = true →
      (unwind vs k).typed P R₀
  | .stop, _, _, hk, hv => by simp only [Kont.typed] at hk; subst hk; exact hv
  | .seq _ k, _, _, hk, hv => unwind_typed (k := k) hk.2 hv
  | .frame xs σ k, _, _, hk, hv => by
    obtain ⟨Γ', R', hσ, hr, hk⟩ := hk
    simp only [unwind, retsFit_length hr, valsFit_length hv, ite_true]
    exact ⟨Γ', R', rfl, Store.wt_setMany hσ hr hv, hk⟩

theorem step_typed {P : Prog} (hP : P.ok = true) {R₀ : List Ty} {c : Config}
    (hc : c.typed P R₀) : (step P c).typed P R₀ := by
  match c, hc with
  | .done _, hc => exact hc
  | .fault _, hc => exact hc
  | .run s k σ, ⟨Γ, R, hs, hσ, hk⟩ =>
    cases s with
    | skip =>
      cases k with
      | seq t k => exact ⟨Γ, R, hk.1, hσ, hk.2⟩
      | stop => simp [step, Config.typed]
      | frame => simp [step, Config.typed]
    | assign l x e =>
      simp only [Stmt.ok] at hs
      split at hs
      · next t ht =>
        rcases AExp.eval_fits hσ hs with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
        · simp only [step, hv]
          exact ⟨Γ, R, rfl, Store.wt_set hσ (by intro u hu; rw [ht] at hu; cases hu; exact tv), hk⟩
        · simpa only [step, hf, Config.typed] using nf
      · simp at hs
    | assignB l x b =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      rcases BExp.eval_ok hσ b hs.1 with ⟨v, hv⟩ | ⟨f, hf, nf⟩
      · simp only [step, hv]
        refine ⟨Γ, R, rfl, Store.wt_set hσ ?_, hk⟩
        intro u hu
        have h1 := hs.2
        rw [hu] at h1
        exact Ty.sub_sound h1 (by cases v <;> simp [Val.hasTy, inRange])
      · simpa only [step, hf, Config.typed] using nf
    | fill l a e i =>
      simp only [Stmt.ok] at hs
      split at hs
      · next lo hi ha =>
        simp only [Bool.and_eq_true] at hs
        rcases AExp.eval_fits hσ hs.1 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
        · rcases AExp.eval_fits hσ hs.2 with ⟨w, hw, tw⟩ | ⟨f, hf, nf⟩
          · obtain ⟨m, rfl, hm⟩ := Val.int_of_hasTy tv
            obtain ⟨n, rfl, hn⟩ := Val.int_of_hasTy tw
            simp only [step, hv, hw, Res.int]
            refine ⟨Γ, R, rfl, Store.wt_set hσ ?_, hk⟩
            intro u hu
            rw [ha] at hu
            cases hu
            exact replicate_hasTy hn hm
          · obtain ⟨m, rfl, hm⟩ := Val.int_of_hasTy tv
            simp only [step, hv, hf, Res.int]; simpa [Config.typed] using nf
        · simp only [step, hf, Res.int]; simpa [Config.typed] using nf
      · simp at hs
    | store l a i e =>
      simp only [Stmt.ok] at hs
      split at hs
      · next lo hi ha =>
        simp only [Bool.and_eq_true] at hs
        obtain ⟨xs, hxs, hl, hr⟩ := Val.arr_of_hasTy (hσ a _ ha)
        rcases AExp.eval_int hσ hs.1 with ⟨n, hn⟩ | ⟨f, hf, nf⟩
        · rcases AExp.eval_fits hσ hs.2 with ⟨v, hv, tv⟩ | ⟨f, hf, nf⟩
          · obtain ⟨m, rfl, hm⟩ := Val.int_of_hasTy tv
            simp only [step, hn, hv, Res.int, hxs]
            split
            · refine ⟨Γ, R, rfl, Store.wt_set hσ ?_, hk⟩
              intro u hu
              rw [ha] at hu
              cases hu
              simp [Val.hasTy, setI_length, hl, setI_range hr hm]
            · simp [Config.typed]
          · simpa only [step, hn, hf, Res.int, Config.typed] using nf
        · simpa only [step, hf, Res.int, Config.typed] using nf
      · simp at hs
    | seq s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      exact ⟨Γ, R, hs.1, hσ, hs.2, hk⟩
    | ite l b s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      rcases BExp.eval_ok hσ b hs.1.1 with ⟨v, hv⟩ | ⟨f, hf, nf⟩
      · cases v <;> simp only [step, hv]
        · exact ⟨Γ, R, hs.2, hσ, hk⟩
        · exact ⟨Γ, R, hs.1.2, hσ, hk⟩
      · simpa only [step, hf, Config.typed] using nf
    | «while» l b inv dec s =>
      have hw := hs
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      rcases BExp.eval_ok hσ b hs.1.1.1 with ⟨v, hv⟩ | ⟨f, hf, nf⟩
      · cases v <;> simp only [step, hv]
        · exact ⟨Γ, R, rfl, hσ, hk⟩
        · exact ⟨Γ, R, hs.2, hσ, hw, hk⟩
      · simpa only [step, hf, Config.typed] using nf
    | assert l b =>
      rcases BExp.eval_ok hσ b hs with ⟨v, hv⟩ | ⟨f, hf, nf⟩
      · cases v <;> simp only [step, hv]
        · simp [Config.typed]
        · exact ⟨Γ, R, rfl, hσ, hk⟩
      · simpa only [step, hf, Config.typed] using nf
    | prove l p => exact ⟨Γ, R, rfl, hσ, hk⟩
    | call l xs f args =>
      simp only [Stmt.ok] at hs
      split at hs
      · next fd hfd =>
        simp only [Bool.and_eq_true] at hs
        have hfok := Fn.ok_iff (List.all_eq_true.mp hP fd (List.mem_of_getElem? hfd))
        rcases evalArgs_typed hσ args _ hs.1 with ⟨vs, hvs, tvs⟩ | ⟨e, he, ne⟩
        · have hlen : vs.length = fd.params.length := by simpa [tys] using valsFit_length tvs
          simp only [step, hvs, hfd, hlen, ite_true]
          exact ⟨fd.env, tys fd.rets, hfok.body, Fn.entry_wt hfok tvs, Γ, R, hσ, hs.2, hk⟩
        · simpa only [step, he, Config.typed] using ne
      · simp at hs
    | ret l es =>
      rcases evalArgs_typed hσ es _ hs with ⟨vs, hvs, tvs⟩ | ⟨f, hf, nf⟩
      · simp only [step, hvs]
        exact unwind_typed hk tvs
      · simpa only [step, hf, Config.typed] using nf

/-- The start of a call of `f` from outside the program. -/
def Fn.start (f : Fn) (vs : List Val) : Config := .run f.body .stop (f.entry vs)

theorem runN_typed {P : Prog} (hP : P.ok = true) {R₀ : List Ty} :
    ∀ (n : Nat) {c : Config}, c.typed P R₀ → (runN P n c).typed P R₀
  | 0, _, hc => hc
  | n + 1, _, hc => runN_typed hP n (step_typed hP hc)

/-- **Type safety.** A type-checked program that is started with arguments of the right types is
never `stuck`, and results have the declared types. (Progress and preservation in one statement:
`step` is total, and `stuck` is where it sends every ill-typed configuration.) -/
theorem type_safety {P : Prog} (hP : P.ok = true) {f : Fn} (hf : f ∈ P) {vs : List Val}
    (hv : valsFit vs (tys f.params) = true) (n : Nat) :
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true
    | .fault e => e ≠ .stuck := by
  have hfok := Fn.ok_iff (List.all_eq_true.mp hP f hf)
  have h : (runN P n (f.start vs)).typed P (tys f.rets) :=
    runN_typed hP n ⟨f.env, tys f.rets, hfok.body, Fn.entry_wt hfok hv, rfl⟩
  split <;> simp_all [Config.typed]

end Troth
