import Troth.SymExec
import Troth.Total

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

/-- The factors of a product. -/
def Term.factors : Term → List Term
  | .bin .mul a b => a.factors ++ b.factors
  | t => [t]

def insertFactor (t : Term) : List Term → List Term
  | [] => [t]
  | u :: r => if (compare t u).isLE then t :: u :: r else u :: insertFactor t r

def product : List Term → Term
  | [] => .lit 1
  | [t] => t
  | t :: r => .bin .mul t (product r)

/-- `a * b` with its factors in a fixed order, so that equal products are equal terms. -/
def monomial (a b : Term) : Term :=
  product ((a.factors ++ b.factors).foldr insertFactor [])

/-- `t * b` -/
def Lin.scale (t : Term) (b : Lin) : Lin :=
  b.terms.foldr (fun d r => r.addMul d.1 ⟨0, [(1, monomial t d.2)]⟩) ⟨0, addTerm b.const t []⟩

def Lin.mul (a b : Lin) : Lin :=
  a.terms.foldr (fun d r => r.addMul d.1 (b.scale d.2)) ((⟨0, []⟩ : Lin).addMul a.const b)

/-- Products with more terms than this aren't multiplied out. -/
def maxProduct : Nat := 64

def Term.lin : Term → Lin
  | .lit n => ⟨n, []⟩
  | .bin .add a b => a.lin.addMul 1 b.lin
  | .bin .sub a b => a.lin.addMul (-1) b.lin
  | .bin .mul a b =>
    let ea := a.lin
    let eb := b.lin
    if ea.isConst then (⟨0, []⟩ : Lin).addMul ea.const eb
    else if eb.isConst then (⟨0, []⟩ : Lin).addMul eb.const ea
    else if ea.terms.length * eb.terms.length ≤ maxProduct then ea.mul eb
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
  | mulCong (a b c : Term)
  | aeqRefl (a : Term)
  | divVar (a d : Term)
  | selOut (a i : Term)
  | aeqTrans (a b c : Term)
  | aeqExt (a b : Term)
  /-- These are about tables, which are lists of columns, as in `Form.perm`. -/
  | permEq (as bs : List Term)
  | permTrans (as bs cs : List Term)
  | permLen (as bs : List Term)
  | permSwap (as : List Term) (i j : Term)
  | permIndex (as bs : List Term) (p : Term)
  deriving Repr, Inhabited

/-- All of them. -/
def Form.ands (p : Form) (qs : List Form) : Form := qs.foldl .and p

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
  | .mulCong a b c => some (.imp (.cmp .eq a b) (.cmp .eq (.bin .mul a c) (.bin .mul b c)))
  | .aeqRefl a => some (.aeq a a)
  | .divVar a d =>
    let q := Term.bin .div a d
    let r := Term.bin .mod a d
    some (.imp (.not (.cmp .eq d (.lit 0)))
      (.and (.cmp .eq a (.bin .add (.bin .mul d q) r))
        (.and (.and (.imp (.cmp .le (.lit 0) a) (.cmp .le (.lit 0) r))
            (.imp (.cmp .le a (.lit 0)) (.cmp .le r (.lit 0))))
          (.and (.imp (.cmp .lt (.lit 0) d)
              (.and (.cmp .lt (.bin .sub (.lit 0) d) r) (.cmp .lt r d)))
            (.imp (.cmp .lt d (.lit 0))
              (.and (.cmp .lt d r) (.cmp .lt r (.bin .sub (.lit 0) d))))))))
  | .selOut a i =>
    some (.imp (.or (.cmp .lt i (.lit 0)) (.cmp .le (.len a) i)) (.cmp .eq (.sel a i) (.lit 0)))
  | .aeqTrans a b c => some (.imp (.and (.aeq a b) (.aeq c b)) (.aeq a c))
  | .aeqExt a b =>
    if a.closed 0 && b.closed 0 then
      some (.imp (.and (.cmp .eq (.len a) (.len b))
        (.all (.lit 0) (.len a) (.cmp .eq (.sel a (.bvar 0)) (.sel b (.bvar 0))))) (.aeq a b))
    else none
  | .permEq (a :: as) (b :: bs) =>
    if as.length = bs.length then
      some (.imp (.ands (.aeq a b) (List.zipWith .aeq as bs)) (.perm (a :: as) (b :: bs)))
    else none
  | .permTrans as bs cs => some (.imp (.and (.perm as bs) (.perm cs bs)) (.perm as cs))
  -- Only the first columns say how many rows there are.
  | .permLen (a :: as) (b :: bs) => some (.imp (.perm (a :: as) (b :: bs)) (.cmp .eq (.len a) (.len b)))
  -- Every column has to have both rows: one that is shorter would lose or keep a value where the others swap.
  | .permSwap (a :: as) i j =>
    some (.imp (.ands (.and (.and (.cmp .le (.lit 0) i) (.cmp .lt i (.len a)))
        (.and (.cmp .le (.lit 0) j) (.cmp .lt j (.len a))))
        (as.map fun a => .and (.cmp .lt i (.len a)) (.cmp .lt j (.len a))))
      (.perm ((a :: as).map fun a => .upd (.upd a i (.sel a j)) j (.sel a i)) (a :: as)))
  -- Row `k` of `as` is row `p[k]` of `bs`, and no row is taken twice. How long `p` and the other columns are doesn't matter:
  -- where they end, `sel` is 0, and so is the row.
  | .permIndex (a :: as) (b :: bs) p =>
    if as.length = bs.length && (p :: a :: as ++ b :: bs).all (·.closed 0) then
      let i := Term.sel p (.bvar 0)
      some (.imp (.and (.cmp .eq (.len a) (.len b))
          (.and (.all (.lit 0) (.len a) (.ands (.and (.cmp .le (.lit 0) i) (.cmp .lt i (.len b)))
              (List.zipWith (fun a b => .cmp .eq (.sel a (.bvar 0)) (.sel b i)) (a :: as) (b :: bs))))
            (.all (.lit 0) (.len a) (.all (.lit 0) (.bvar 0) (.not (.cmp .eq i (.sel p (.bvar 1))))))))
        (.perm (a :: as) (b :: bs)))
    else none
  | .permEq _ _ | .permLen _ _ | .permSwap _ _ _ | .permIndex _ _ _ => none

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
def Term.inst (t : Term) (d : Nat) (u : Term) : Term :=
  match u with
  | .lit n => .lit n
  | .var x => .var x
  | .bvar i => if i = d then t else .bvar i
  | .bin op a b => .bin op (Term.inst t d a) (Term.inst t d b)
  | .len a => .len (Term.inst t d a)
  | .sel a i => .sel (Term.inst t d a) (Term.inst t d i)
  | .upd a i v => .upd (Term.inst t d a) (Term.inst t d i) (Term.inst t d v)

def Form.inst (t : Term) (d : Nat) : Form → Form
  | .lit b => .lit b
  | .cmp c a b => .cmp c (Term.inst t d a) (Term.inst t d b)
  | .aeq a b => .aeq (Term.inst t d a) (Term.inst t d b)
  | .perm as bs => .perm (as.map (Term.inst t d)) (bs.map (Term.inst t d))
  | .hasTy u ty => .hasTy (Term.inst t d u) ty
  | .not p => .not (Form.inst t d p)
  | .and p q => .and (Form.inst t d p) (Form.inst t d q)
  | .or p q => .or (Form.inst t d p) (Form.inst t d q)
  | .imp p q => .imp (Form.inst t d p) (Form.inst t d q)
  | .all lo hi p => .all (Term.inst t d lo) (Term.inst t d hi) (Form.inst t (d + 1) p)

def Term.isBvar : Term → Bool
  | .bvar _ => true
  | _ => false

/-- No bound variable is used as an array. -/
def Term.sorted : Term → Bool
  | .lit _ | .var _ | .bvar _ => true
  | .bin _ a b => a.sorted && b.sorted
  | .len a => !a.isBvar && a.sorted
  | .sel a i => !a.isBvar && a.sorted && i.sorted
  | .upd a i v => !a.isBvar && a.sorted && i.sorted && v.sorted

def Form.sorted : Form → Bool
  | .lit _ => true
  | .cmp _ a b => a.sorted && b.sorted
  | .aeq a b => !a.isBvar && !b.isBvar && a.sorted && b.sorted
  | .perm as bs => as.all (fun a => !a.isBvar && a.sorted) && bs.all (fun b => !b.isBvar && b.sorted)
  | .hasTy t _ => !t.isBvar && t.sorted
  | .not p => p.sorted
  | .and p q | .or p q | .imp p q => p.sorted && q.sorted
  | .all lo hi p => lo.sorted && hi.sorted && p.sorted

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
      t.closed 0 && p.closed 1 && p.sorted &&
        c.check (Γ ++ [.imp (.and (.cmp .le lo t) (.cmp .lt t hi)) (Form.inst t 0 p)])
    | _ => false
  | .skolem i c, Γ =>
    match Γ[i]? with
    | some (.not (.all lo hi p)) =>
      let y := Term.var (boundAll Γ)
      p.closed 1 && p.sorted &&
        c.check (Γ ++ [.cmp .le lo y, .cmp .lt y hi, .not (Form.inst y 0 p)])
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

def prodEval (α : Var → Val) (ts : List Term) : Int :=
  ts.foldr (fun t n => (t.eval α []).toInt * n) 1

theorem prodEval_append {α : Var → Val} : ∀ ts us : List Term,
    prodEval α (ts ++ us) = prodEval α ts * prodEval α us
  | [], us => by simp [prodEval]
  | t :: ts, us => by
    have := prodEval_append (α := α) ts us
    simp only [prodEval] at this
    simp only [prodEval, List.cons_append, List.foldr_cons, this, Int.mul_assoc]

theorem Term.factors_eval {α : Var → Val} : ∀ t : Term,
    prodEval α t.factors = (t.eval α []).toInt := by
  intro t
  induction t with
  | bin op a b iha ihb =>
    cases op with
    | mul => simp [Term.factors, prodEval_append, iha, ihb, Term.eval, Val.toInt, Op.eval]
    | _ => simp [Term.factors, prodEval]
  | _ => simp [Term.factors, prodEval]

theorem insertFactor_eval {α : Var → Val} (t : Term) : ∀ ts : List Term,
    prodEval α (insertFactor t ts) = (t.eval α []).toInt * prodEval α ts
  | [] => rfl
  | u :: r => by
    simp only [insertFactor]
    split
    · rfl
    · have := insertFactor_eval (α := α) t r
      simp only [prodEval] at this
      simp only [prodEval, List.foldr_cons, this, Int.mul_left_comm]

theorem product_eval {α : Var → Val} : ∀ ts : List Term,
    ((product ts).eval α []).toInt = prodEval α ts
  | [] => rfl
  | [t] => by simp [product, prodEval]
  | t :: u :: r => by
    have := product_eval (α := α) (u :: r)
    simp only [product, Term.eval, Val.toInt, Op.eval, prodEval, List.foldr_cons] at this ⊢
    rw [← this]

theorem monomial_eval {α : Var → Val} (a b : Term) :
    ((monomial a b).eval α []).toInt = (a.eval α []).toInt * (b.eval α []).toInt := by
  have sort : ∀ ts : List Term, prodEval α (ts.foldr insertFactor []) = prodEval α ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.foldr_cons, insertFactor_eval, ih]; rfl
  rw [monomial, product_eval, sort, prodEval_append, Term.factors_eval, Term.factors_eval]

theorem Lin.scale_eval {α : Var → Val} (t : Term) (b : Lin) :
    (b.scale t).eval α = (t.eval α []).toInt * b.eval α := by
  have key : ∀ (ts : List (Int × Term)) (r : Lin),
      (ts.foldr (fun d r => r.addMul d.1 ⟨0, [(1, monomial t d.2)]⟩) r).eval α =
        r.eval α + (t.eval α []).toInt * (ts.map fun d => d.1 * (d.2.eval α []).toInt).sum := by
    intro ts r
    induction ts with
    | nil => simp
    | cons d ts ih =>
      have hm : (⟨0, [(1, monomial t d.2)]⟩ : Lin).eval α =
          (t.eval α []).toInt * (d.2.eval α []).toInt := by simp [Lin.eval, monomial_eval]
      rw [List.foldr_cons, Lin.addMul_eval, ih, hm, List.map_cons, List.sum_cons, Int.mul_add,
        Int.mul_left_comm d.1]
      omega
  rw [Lin.scale, key]
  simp only [Lin.eval, addTerm_eval, List.map_nil, List.sum_nil, Int.mul_add, Int.zero_add,
    Int.add_zero, Int.mul_comm b.const]

theorem Lin.mul_eval {α : Var → Val} (a b : Lin) : (a.mul b).eval α = a.eval α * b.eval α := by
  have key : ∀ (ts : List (Int × Term)) (r : Lin),
      (ts.foldr (fun d r => r.addMul d.1 (b.scale d.2)) r).eval α =
        r.eval α + (ts.map fun d => d.1 * (d.2.eval α []).toInt).sum * b.eval α := by
    intro ts r
    induction ts with
    | nil => simp
    | cons d ts ih =>
      rw [List.foldr_cons, Lin.addMul_eval, ih, Lin.scale_eval, List.map_cons, List.sum_cons,
        Int.add_mul, Int.mul_assoc]
      omega
  rw [Lin.mul, key, Lin.addMul_eval]
  simp only [Lin.eval, List.map_nil, List.sum_nil, Int.zero_add, Int.add_mul]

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
        · split
          · rw [Lin.mul_eval, iha, ihb]; rfl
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
    first
      | omega
      | simp only [Lin.eval, List.map_nil, List.sum_nil]; omega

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

theorem Term.inst_eval {α : Var → Val} {t : Term} (ht : t.closed 0 = true) : ∀ (u : Term)
    (ρ : List Int), u.closed (ρ.length + 1) = true → u.sorted = true →
      ((Term.inst t ρ.length u).eval α ρ).toInt = (u.eval α (ρ ++ [(t.eval α []).toInt])).toInt ∧
      (u.isBvar = false →
        (Term.inst t ρ.length u).eval α ρ = u.eval α (ρ ++ [(t.eval α []).toInt])) := by
  intro u
  induction u with
  | lit | var => intros; exact ⟨rfl, fun _ => rfl⟩
  | bvar i =>
    intro ρ hc _
    simp only [Term.closed, decide_eq_true_eq] at hc
    refine ⟨?_, by simp [Term.isBvar]⟩
    simp only [Term.inst]
    split
    · next h =>
      subst h
      rw [Term.eval_closed ht]
      simp [Term.eval, List.getD_eq_getElem?_getD, Val.toInt]
    · next h =>
      have : i < ρ.length := by omega
      simp [Term.eval, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
  | bin op a b iha ihb =>
    intro ρ hc hs
    simp only [Term.closed, Term.sorted, Bool.and_eq_true] at hc hs
    simp only [Term.inst, Term.eval, (iha ρ hc.1 hs.1).1, (ihb ρ hc.2 hs.2).1]
    exact ⟨trivial, fun _ => trivial⟩
  | len a iha =>
    intro ρ hc hs
    simp only [Term.closed, Term.sorted, Bool.and_eq_true, Bool.not_eq_true'] at hc hs
    simp only [Term.inst, Term.eval, (iha ρ hc hs.2).2 hs.1]
    exact ⟨trivial, fun _ => trivial⟩
  | sel a i iha ihi =>
    intro ρ hc hs
    simp only [Term.closed, Term.sorted, Bool.and_eq_true, Bool.not_eq_true'] at hc hs
    simp only [Term.inst, Term.eval, (iha ρ hc.1 hs.1.2).2 hs.1.1, (ihi ρ hc.2 hs.2).1]
    exact ⟨trivial, fun _ => trivial⟩
  | upd a i v iha ihi ihv =>
    intro ρ hc hs
    simp only [Term.closed, Term.sorted, Bool.and_eq_true, Bool.not_eq_true'] at hc hs
    simp only [Term.inst, Term.eval, (iha ρ hc.1.1 hs.1.1.2).2 hs.1.1.1, (ihi ρ hc.1.2 hs.1.2).1,
      (ihv ρ hc.2 hs.2).1]
    exact ⟨trivial, fun _ => trivial⟩

theorem Form.inst_eval {α : Var → Val} {t : Term} (ht : t.closed 0 = true) :
    ∀ (p : Form) (ρ : List Int), p.closed (ρ.length + 1) = true → p.sorted = true →
      (Form.inst t ρ.length p).eval α ρ = p.eval α (ρ ++ [(t.eval α []).toInt]) := by
  have hT := Term.inst_eval (α := α) ht
  intro p
  induction p with
  | lit => intros; rfl
  | cmp c a b =>
    intro ρ hc hs
    simp only [Form.closed, Form.sorted, Bool.and_eq_true] at hc hs
    simp only [Form.inst, Form.eval, (hT _ ρ hc.1 hs.1).1, (hT _ ρ hc.2 hs.2).1]
  | aeq a b =>
    intro ρ hc hs
    simp only [Form.closed, Form.sorted, Bool.and_eq_true, Bool.not_eq_true'] at hc hs
    simp only [Form.inst, Form.eval, (hT _ ρ hc.1 hs.1.2).2 hs.1.1.1, (hT _ ρ hc.2 hs.2).2 hs.1.1.2]
  | perm as bs =>
    intro ρ hc hs
    have same : ∀ {ts : List Term}, ts.all (·.closed (ρ.length + 1)) = true → ts.all (fun a => !a.isBvar && a.sorted) = true →
        ts.map (fun u => ((Term.inst t ρ.length u).eval α ρ).toArr) =
          ts.map fun u => (u.eval α (ρ ++ [(t.eval α []).toInt])).toArr := by
      intro ts h1 h2
      refine List.map_congr_left fun u hu => ?_
      have h2 := List.all_eq_true.mp h2 u hu
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
      exact congrArg Val.toArr ((hT u ρ (List.all_eq_true.mp h1 u hu) h2.2).2 h2.1)
    simp only [Form.closed, Form.sorted, Bool.and_eq_true] at hc hs
    simp only [Form.inst, Form.eval, List.map_map, Function.comp_def, same hc.1 hs.1, same hc.2 hs.2]
  | hasTy u ty =>
    intro ρ hc hs
    simp only [Form.closed, Form.sorted, Bool.and_eq_true, Bool.not_eq_true'] at hc hs
    simp only [Form.inst, Form.eval, (hT _ ρ hc hs.2).2 hs.1]
  | not p ih =>
    intro ρ hc hs
    simp only [Form.inst, Form.eval, ih ρ hc hs]
  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>
    intro ρ hc hs
    simp only [Form.closed, Form.sorted, Bool.and_eq_true] at hc hs
    simp only [Form.inst, Form.eval, ihp ρ hc.1 hs.1, ihq ρ hc.2 hs.2]
  | all lo hi p ih =>
    intro ρ hc hs
    simp only [Form.closed, Form.sorted, Bool.and_eq_true] at hc hs
    simp only [Form.inst, Form.eval, (hT _ ρ hc.1.1 hs.1.1).1, (hT _ ρ hc.1.2 hs.1.2).1]
    congr 1
    funext k
    exact ih (k :: ρ) hc.2 hs.2

theorem tmod_signs {a d : Int} (hd : ¬ d = 0) :
    (0 ≤ a → 0 ≤ Int.tmod a d) ∧ (a ≤ 0 → Int.tmod a d ≤ 0) ∧
      (Int.tmod a d < d.natAbs ∧ -(d.natAbs : Int) < Int.tmod a d) := by
  have pos : ∀ b : Int, 0 ≤ b → 0 ≤ Int.tmod b d ∧ Int.tmod b d < d.natAbs := by
    intro b hb
    refine ⟨Int.tmod_nonneg d hb, ?_⟩
    rcases Int.lt_or_gt_of_ne hd with h | h
    · have := Int.tmod_lt_of_pos b (b := -d) (by omega)
      rw [Int.tmod_neg] at this
      omega
    · have := Int.tmod_lt_of_pos b h
      omega
  have h1 := pos a
  have h2 := pos (-a)
  rw [Int.neg_tmod] at h2
  omega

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
          simp [h1, hl]
      · have : i.toNat ≠ j.toNat := by omega
        simp [this, e]

/-- Swapping two rows in every column swaps the rows. -/
theorem swap_rows {cs : List (List Int)} {x y : Int} (h : ∀ c ∈ cs, (0 ≤ x ∧ x < c.length) ∧ 0 ≤ y ∧ y < c.length) :
    (columnRows (cs.map fun c => setI (setI c x (getI c y)) y (getI c x))).Perm (columnRows cs) := by
  cases cs with
  | nil => exact .refl _
  | cons c cs =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h c (.head _)
    have len : (columnRows (c :: cs)).length = c.length := by simp [columnRows]
    have hx : x.toNat < (columnRows (c :: cs)).length := by omega
    have hy : y.toNat < (columnRows (c :: cs)).length := by omega
    refine List.Perm.trans (.of_eq ?_) (List.set_set_perm hx hy)
    refine List.ext_getElem (by simp [columnRows, setI_length]) fun k k1 k2 => ?_
    have hk : k < c.length := by simpa [columnRows, setI_length] using k1
    simp only [List.getElem_set, columnRows, List.getElem_map, List.getElem_range, List.map_map]
    -- What a column has at `k` after the swap.
    have one : ∀ d ∈ c :: cs, (setI (setI d x (getI d y)) y (getI d x)).getD k 0 =
        if y.toNat = k then d.getD x.toNat 0 else if x.toNat = k then d.getD y.toNat 0 else d.getD k 0 := by
      intro d hd
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h d hd
      have := getI_setI (xs := setI d x (getI d y)) (i := y) (j := k) (v := getI d x)
      rw [getI_setI (xs := d) (i := x) (v := getI d y), setI_length] at this
      have hx' : ¬ x < 0 := by omega
      have hy' : ¬ y < 0 := by omega
      have hk' : ¬ (k : Int) < 0 := by omega
      simp only [getI, hk', hx', hy', ite_false, Int.toNat_natCast] at this ⊢
      have ex : x.toNat = k ↔ x = k := by omega
      have ey : y.toNat = k ↔ y = k := by omega
      simp only [this, ex, ey, h1, h2, h3, h4, and_true]
    split
    · next e => exact List.map_congr_left fun d hd => (one d hd).trans (ite_eq_left e)
    · next e =>
      split
      · next e' => exact List.map_congr_left fun d hd => (one d hd).trans ((ite_eq_right e).trans (ite_eq_left e'))
      · next e' => exact List.map_congr_left fun d hd => (one d hd).trans ((ite_eq_right e).trans (ite_eq_right e'))

theorem nodup_length : ∀ {n : Nat} {p : List Nat}, p.Nodup → (∀ x ∈ p, x < n) → p.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x (.head _)) (Nat.not_lt_zero x)
  | n + 1, p, hd, h => by
    have := nodup_length (n := n) (hd.erase n) fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have : x ≠ n := fun e => hd.not_mem_erase (e ▸ hx)
      omega
    have := @List.length_erase _ _ _ n p
    split at this <;> omega

/-- `n` different numbers below `n` are all of them. -/
theorem perm_range : ∀ {n : Nat} {p : List Nat}, p.Nodup → (∀ x ∈ p, x < n) → p.length = n → p.Perm (List.range n)
  | 0, p, _, _, hl => by simp [List.length_eq_zero_iff.mp hl]
  | n + 1, p, hd, h, hl => by
    have low : ∀ x ∈ p.erase n, x < n := fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have : x ≠ n := fun e => hd.not_mem_erase (e ▸ hx)
      omega
    have hn : n ∈ p := Decidable.byContradiction fun hn => by
      have := nodup_length (hd.erase n) low
      rw [List.erase_of_not_mem hn] at this; omega
    have ih := perm_range (hd.erase n) low (by rw [List.length_erase_of_mem hn]; omega)
    rw [List.range_succ]
    exact (List.perm_cons_erase hn).trans ((ih.cons n).trans (List.perm_append_singleton n _).symm)

/-- Taking each row once, in any order, is a permutation of the rows. -/
theorem index_rows {as bs : List (List Int)} {f : Nat → Nat} (hl : (as.headD []).length = (bs.headD []).length)
    (hb : ∀ k < (as.headD []).length, f k < (bs.headD []).length)
    (hd : ∀ k < (as.headD []).length, ∀ j < k, f j ≠ f k)
    (he : ∀ k < (as.headD []).length, as.map (·.getD k 0) = bs.map (·.getD (f k) 0)) :
    (columnRows as).Perm (columnRows bs) := by
  have all : ((List.range (as.headD []).length).map f).Perm (List.range (bs.headD []).length) := by
    refine perm_range ?_ (by simpa using hb) (by simpa using hl)
    refine List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem fun hj hk h => ?_)
    exact hd _ (List.mem_range.mp hk) _ h
  refine .trans (.of_eq ?_) (all.map fun k => bs.map (·.getD k 0))
  rw [List.map_map]
  exact List.map_congr_left fun k hk => he k (List.mem_range.mp hk)

theorem Val.toInt_int {n : Int} : (Val.int n).toInt = n := rfl
theorem Val.toArr_arr {xs : List Int} : (Val.arr xs).toArr = xs := rfl

theorem Form.eval_imp {α : Var → Val} {ρ : List Int} {p q : Form} :
    (Form.imp p q).eval α ρ = true ↔ (p.eval α ρ = true → q.eval α ρ = true) := by
  simp only [Form.eval, Bool.or_eq_true, Bool.not_eq_true']
  cases p.eval α ρ <;> simp

theorem Form.eval_and {α : Var → Val} {ρ : List Int} {p q : Form} :
    (Form.and p q).eval α ρ = true ↔ p.eval α ρ = true ∧ q.eval α ρ = true := by
  simp only [Form.eval, Bool.and_eq_true]

theorem Form.eval_ands {α : Var → Val} {ρ : List Int} {qs : List Form} : ∀ {p : Form},
    (Form.ands p qs).eval α ρ = true ↔ p.eval α ρ = true ∧ ∀ q ∈ qs, q.eval α ρ = true := by
  induction qs with
  | nil => intro p; simp [ands]
  | cons q qs ih =>
    intro p
    show (Form.ands (p.and q) qs).eval α ρ = true ↔ _
    rw [ih, eval_and, List.forall_mem_cons, and_assoc]

theorem Form.eval_not {α : Var → Val} {ρ : List Int} {p : Form} :
    (Form.not p).eval α ρ = true ↔ ¬ p.eval α ρ = true := by
  simp only [Form.eval, Bool.not_eq_true', Bool.not_eq_true]

theorem Form.eval_cmp {α : Var → Val} {ρ : List Int} {a b : Term} :
    ((Form.cmp .le a b).eval α ρ = true ↔ (a.eval α ρ).toInt ≤ (b.eval α ρ).toInt) ∧
    ((Form.cmp .lt a b).eval α ρ = true ↔ (a.eval α ρ).toInt < (b.eval α ρ).toInt) ∧
    ((Form.cmp .eq a b).eval α ρ = true ↔ (a.eval α ρ).toInt = (b.eval α ρ).toInt) := by
  simp only [Form.eval, Cmp.eval, decide_eq_true_eq, and_self]

theorem Form.eval_all {α : Var → Val} {ρ : List Int} {lo hi : Term} {p : Form} : (Form.all lo hi p).eval α ρ = true ↔
    ∀ k, (lo.eval α ρ).toInt ≤ k → k < (hi.eval α ρ).toInt → p.eval α (k :: ρ) = true := by
  simp only [Form.eval, allInRange_iff]

theorem Lemma.form_sound {α : Var → Val} {l : Lemma} {p : Form} (h : l.form = some p) :
    p.eval α [] = true := by
  cases l with
  | selUpd a i v j =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_and, Form.eval_not, Form.eval_cmp, Term.eval, Val.toInt_int,
      Val.toArr_arr, getI_setI]
    refine ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right fun h' => h h'.1]⟩
  | div a d =>
    simp only [Lemma.form] at h
    split at h
    · next hd =>
      simp only [Option.some.injEq] at h
      subst h
      have := tmod_bounds (a := (a.eval α []).toInt) hd
      simp only [Form.eval_imp, Form.eval_and, Form.eval_cmp, Term.eval, Val.toInt_int, Op.eval]
      refine ⟨this.1, this.2.1, fun h => ⟨?_, (this.2.2 h).2⟩⟩
      have := (this.2.2 h).1
      omega
    · simp at h
  | congSel a i j =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_cmp, Term.eval, Val.toInt_int]
    intro e; rw [e]
  | congArr a b i =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_and, Form.eval_cmp, Term.eval, Val.toInt_int]
    intro e
    simp only [Form.eval, decide_eq_true_eq] at e
    rw [e]; exact ⟨rfl, rfl⟩
  | mulMono a b c =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_and, Form.eval_cmp, Term.eval, Val.toInt_int, Op.eval]
    exact fun h => Int.mul_le_mul_of_nonneg_right h.1 h.2
  | mulCong a b c =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_cmp, Term.eval, Val.toInt_int, Op.eval]
    intro e; rw [e]
  | aeqRefl a =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp [Form.eval]
  | divVar a d =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_and, Form.eval_not, Form.eval_cmp, Term.eval, Val.toInt_int,
      Op.eval]
    generalize (a.eval α []).toInt = x
    generalize (d.eval α []).toInt = y
    intro hd
    obtain ⟨h1, h2, h3⟩ := tmod_signs (a := x) hd
    exact ⟨(Int.mul_tdiv_add_tmod x y).symm, ⟨h1, h2⟩, fun h => ⟨by omega, by omega⟩,
      fun h => ⟨by omega, by omega⟩⟩
  | selOut a i =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    rw [Form.eval_imp]
    simp only [Form.eval, Bool.or_eq_true, Cmp.eval, Term.eval, Val.toInt_int]
    intro h
    have h := h.imp of_decide_eq_true of_decide_eq_true
    refine decide_eq_true ?_
    unfold getI
    split
    · rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  | aeqTrans a b c =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    simp only [Form.eval_imp, Form.eval_and]
    simp only [Form.eval, decide_eq_true_eq]
    exact fun h => h.1.trans h.2.symm
  | aeqExt a b =>
    simp only [Lemma.form] at h
    split at h
    · next hc =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      rw [Form.eval_imp, Form.eval_and]
      simp only [Form.eval, Cmp.eval, Term.eval, decide_eq_true_eq, Val.toInt_int]
      intro ⟨hl, he⟩
      rw [allInRange_iff] at he
      refine List.ext_getElem (Int.ofNat_inj.mp (of_decide_eq_true hl)) fun i h1 h2 => ?_
      have := of_decide_eq_true (he i (by omega) (by omega))
      rw [Term.eval_closed hc.1, Term.eval_closed hc.2] at this
      have h0 : ¬ ((i : Int) < 0) := by omega
      simpa [getI, h0, h1, h2] using this
    · simp at h
  | permEq as bs =>
    cases as with
    | nil => simp [Lemma.form] at h
    | cons a as =>
    cases bs with
    | nil => simp [Lemma.form] at h
    | cons b bs =>
    simp only [Lemma.form, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨hl, rfl⟩ := h
    rw [Form.eval_imp, Form.eval_ands]
    simp only [Form.eval, decide_eq_true_eq, List.map_cons]
    intro ⟨h1, h2⟩
    have : ∀ {as bs : List Term}, as.length = bs.length → (∀ q ∈ List.zipWith Form.aeq as bs, q.eval α [] = true) →
        as.map (fun a => (a.eval α []).toArr) = bs.map fun b => (b.eval α []).toArr := by
      intro as
      induction as with
      | nil => intro bs hl _; cases bs <;> simp_all
      | cons a as ih =>
        intro bs hl h
        cases bs with
        | nil => simp at hl
        | cons b bs =>
          rw [List.zipWith_cons_cons, List.forall_mem_cons] at h
          simp only [Form.eval, decide_eq_true_eq] at h
          rw [List.map_cons, List.map_cons, h.1, ih (by simpa using hl) h.2]
    rw [h1, this hl h2]
  | permTrans as bs cs =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    rw [Form.eval_imp, Form.eval_and]
    simp only [Form.eval, decide_eq_true_eq]
    exact fun h => h.1.trans h.2.symm
  | permLen as bs =>
    cases as with
    | nil => simp [Lemma.form] at h
    | cons a as =>
    cases bs with
    | nil => simp [Lemma.form] at h
    | cons b bs =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    rw [Form.eval_imp]
    simp only [Form.eval_cmp, Term.eval, Val.toInt_int]
    simp only [Form.eval, decide_eq_true_eq]
    exact fun h => congrArg Int.ofNat (by simpa [columnRows] using h.length_eq)
  | permSwap as i j =>
    cases as with
    | nil => simp [Lemma.form] at h
    | cons a as =>
    simp only [Lemma.form, Option.some.injEq] at h
    subst h
    rw [Form.eval_imp, Form.eval_ands]
    simp only [Form.eval_and, Form.eval_cmp, Term.eval, Val.toInt_int, List.forall_mem_map]
    intro ⟨h1, h2⟩
    have := swap_rows (cs := (a :: as).map fun a => (a.eval α []).toArr) (x := (i.eval α []).toInt) (y := (j.eval α []).toInt) (by
      intro c hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h1
      · exact ⟨⟨h1.1.1, (h2 b hb).1⟩, h1.2.1, (h2 b hb).2⟩)
    simp only [Form.eval, decide_eq_true_eq]
    simpa only [List.map_map, Function.comp_def, Term.eval, Val.toArr_arr, Val.toInt_int] using this
  | permIndex as bs p =>
    cases as with
    | nil => simp [Lemma.form] at h
    | cons a as =>
    cases bs with
    | nil => simp [Lemma.form] at h
    | cons b bs =>
    simp only [Lemma.form, Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hc⟩, rfl⟩ := h
    have hc : ∀ t ∈ p :: a :: as ++ b :: bs, ∀ ρ, t.eval α ρ = t.eval α [] := fun t ht ρ =>
      Term.eval_closed (List.all_eq_true.mp hc t ht)
    rw [Form.eval_imp, Form.eval_and, Form.eval_and]
    simp only [Form.eval_all, Form.eval_ands, Form.eval_and, Form.eval_not, Form.eval_cmp, Term.eval, Val.toInt_int]
    intro ⟨h1, h2, h3⟩
    have hp := hc p (by simp)
    simp only [hp, hc b (by simp), List.getD_cons_zero, List.getD_cons_succ] at h2 h3
    have at' : ∀ {xs : List Int} {i : Int}, 0 ≤ i → getI xs i = xs.getD i.toNat 0 := fun h => ite_eq_right (by omega)
    simp only [Form.eval, decide_eq_true_eq]
    refine index_rows (f := fun k => (getI (p.eval α []).toArr k).toNat) (Int.ofNat_inj.mp h1) (fun k hk => ?_) (fun k hk j hj e => ?_)
      fun k hk => ?_
    · have := (h2 k (by omega) (Int.ofNat_lt.mpr hk)).1
      exact (Int.toNat_lt this.1).mpr this.2
    · have h := h3 k (by omega) (Int.ofNat_lt.mpr hk) j (by omega) (Int.ofNat_lt.mpr hj)
      have hk' := (h2 k (by omega) (Int.ofNat_lt.mpr hk)).1.1
      have hj' := (h2 j (by omega) (Int.ofNat_lt.mpr (Nat.lt_trans hj hk))).1.1
      omega
    · obtain ⟨hr, hq⟩ := h2 k (by omega) (Int.ofNat_lt.mpr hk)
      refine List.ext_getElem (by simp [hl]) fun n n1 n2 => ?_
      simp only [List.length_map] at n1 n2
      have := hq _ (List.getElem_mem (by rw [List.length_zipWith]; omega : n < _))
      simp only [List.getElem_zipWith, Form.eval_cmp, Term.eval, Val.toInt_int, List.getD_cons_zero, hp,
        hc _ (List.mem_append_left _ (.tail _ (List.getElem_mem n1))), hc _ (List.mem_append_right _ (List.getElem_mem n2))] at this
      rw [at' hr.1] at this
      simpa only [List.getElem_map, at' (Int.natCast_nonneg k), Int.toNat_natCast] using this

theorem holdAll_one {α : Var → Val} {Γ : List Form} (h : holdAll α Γ) {p : Form}
    (hp : p.eval α [] = true) : holdAll α (Γ ++ [p]) :=
  holdAll_append.mpr ⟨h, by simpa [holdAll] using hp⟩

/-- **Certificate soundness.** An accepted certificate refutes its context. -/
theorem Cert.check_sound : ∀ (c : Cert) {Γ : List Form}, c.check Γ = true → ∀ α, ¬ holdAll α Γ := by
  intro c
  induction c with
  | lin cs =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next e he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have := combine_sound hΓ he
      rw [Lin.eval_const h.1] at this
      omega
    · simp at h
  | contra i j =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next p q hp hq =>
      simp only [decide_eq_true_eq] at h
      subst h
      have h1 := hΓ _ (List.mem_of_getElem? hp)
      have h2 := hΓ _ (List.mem_of_getElem? hq)
      simp [Form.eval, h2] at h1
    · simp at h
  | expand i c ih =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next p hp =>
      exact ih h α (holdAll_append.mpr ⟨hΓ, Form.parts_sound (hΓ p (List.mem_of_getElem? hp))⟩)
    · simp at h
  | cases i c d ihc ihd =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next p q hpq =>
      simp only [Bool.and_eq_true] at h
      simp only [Option.bind_eq_some_iff] at hpq
      obtain ⟨r, hr, hd⟩ := hpq
      rcases Form.disj_sound hd (hΓ r (List.mem_of_getElem? hr)) with hp | hq
      · exact ihc h.1 α (holdAll_one hΓ hp)
      · exact ihd h.2 α (holdAll_one hΓ hq)
    · simp at h
  | split p c d ihc ihd =>
    intro Γ h α hΓ
    simp only [Cert.check, Bool.and_eq_true] at h
    cases hp : p.eval α [] with
    | true => exact ihc h.1 α (holdAll_one hΓ hp)
    | false => exact ihd h.2 α (holdAll_one hΓ (by simp [Form.eval, hp]))
  | inst i t c ih =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next lo hi p hp =>
      simp only [Bool.and_eq_true] at h
      refine ih h.2 α (holdAll_one hΓ ?_)
      have hall := hΓ _ (List.mem_of_getElem? hp)
      simp only [Form.eval, allInRange_iff] at hall
      have he := Form.inst_eval (α := α) h.1.1.1 p [] h.1.1.2 h.1.2
      simp only [List.length_nil, List.nil_append] at he
      rw [Form.eval_imp, Form.eval_and, Form.eval_cmp.1, Form.eval_cmp.2.1, he]
      exact fun hb => hall _ hb.1 hb.2
    · simp at h
  | skolem i c ih =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next lo hi p hp =>
      simp only [Bool.and_eq_true] at h
      have hmem := List.mem_of_getElem? hp
      have hex := hΓ _ hmem
      simp only [Form.eval, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, allInRange_iff,
        Classical.not_forall] at hex
      obtain ⟨k, h1, h2, h3⟩ := hex
      have hb := bound_le_boundAll hmem
      simp only [Form.bound, Nat.max_le] at hb
      refine ih h.2 (put α (boundAll Γ) (.int k)) (holdAll_append.mpr ⟨fun q hq => ?_, ?_⟩)
      · rw [Form.eval_upd (bound_le_boundAll hq)]; exact hΓ q hq
      · have hy : (Term.var (boundAll Γ)).eval (put α (boundAll Γ) (.int k)) [] = .int k := by
          simp [Term.eval, put]
        have he := Form.inst_eval (α := put α (boundAll Γ) (.int k)) (t := .var (boundAll Γ)) rfl p []
          h.1.1 h.1.2
        simp only [List.length_nil, List.nil_append, hy, Form.eval_upd hb.2, Val.toInt] at he
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · simpa only [Form.eval, Cmp.eval, hy, Val.toInt_int, Term.eval_upd hb.1.1, decide_eq_true_eq] using h1
        · simpa only [Form.eval, Cmp.eval, hy, Val.toInt_int, Term.eval_upd hb.1.2, decide_eq_true_eq] using h2
        · simp only [Form.eval, he, Bool.not_eq_true']; exact Bool.eq_false_iff.mpr h3
    · simp at h
  | elem i t c ih =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next a lo hi hp =>
      refine ih h α (holdAll_one hΓ ?_)
      have hty := hΓ _ (List.mem_of_getElem? hp)
      simp only [Form.eval] at hty
      obtain ⟨xs, hx, _, hr⟩ := Val.arr_of_hasTy hty
      simp only [Form.eval_imp, Form.eval_and, Form.eval_cmp, Term.eval, Val.toInt_int, hx,
        Val.toArr_arr]
      intro hb
      have := getI_range hr (by simpa [inBounds] using hb)
      simpa [inRange] using this
    · simp at h
  | lem l c ih =>
    intro Γ h α hΓ
    simp only [Cert.check] at h
    split at h
    · next p hp => exact ih h α (holdAll_one hΓ (Lemma.form_sound hp))
    · simp at h

/-! ## Obligations and programs -/

def Ob.check (o : Ob) (c : Cert) : Bool := c.check (o.hyps ++ [.not o.goal])

theorem Ob.check_sound {o : Ob} {c : Cert} (h : o.check c = true) : o.valid := by
  intro α hh
  cases hg : o.goal.eval α [] with
  | true => rfl
  | false => exact (Cert.check_sound c h α (holdAll_one hh (by simp [Form.eval, hg]))).elim

/-- One certificate per obligation, in order. -/
def checkObs : List Ob → List Cert → Bool
  | [], [] => true
  | o :: os, c :: cs => o.check c && checkObs os cs
  | _, _ => false

theorem checkObs_sound : ∀ {os : List Ob} {cs : List Cert}, checkObs os cs = true → allValid os
  | [], [], _ => by simp [allValid]
  | o :: os, c :: cs, h => by
    simp only [checkObs, Bool.and_eq_true] at h
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact Ob.check_sound h.1
    · exact checkObs_sound h.2 p hp
  | [], _ :: _, h => by simp [checkObs] at h
  | _ :: _, [], h => by simp [checkObs] at h

/-- The obligations of a whole program. -/
def Prog.obs (P : Prog) : List Ob := P.flatMap (Fn.obs P)

/-- What `trothck check` decides. -/
def Prog.check (P : Prog) (cs : List Cert) : Bool := P.ok && checkObs P.obs cs

theorem Prog.check_sound {P : Prog} {cs : List Cert} (h : P.check cs = true) :
    P.ok = true ∧ ∀ f ∈ P, f.verified P := by
  simp only [Prog.check, Bool.and_eq_true] at h
  have hall := checkObs_sound h.2
  exact ⟨h.1, fun g hg => Fn.obs_sound h.1 hg fun o ho => hall o (List.mem_flatMap.mpr ⟨g, hg, ho⟩)⟩

/-- **Soundness of verification** (partial correctness). If the checker accepts `P`, then for every
function, every argument list of the right types that satisfies `req`, and every number of steps, the
run has not faulted, and if it has returned, the results have the right types and satisfy `ens`. -/
theorem verified_sound {P : Prog} {cs : List Cert} (h : P.check cs = true) {f : Fn} (hf : f ∈ P)
    {vs : List Val} (hv : valsFit vs (tys f.params) = true) (hreq : f.req.holds (f.entry vs))
    (n : Nat) :
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs
    | .fault _ => False := by
  obtain ⟨hP, hV⟩ := Prog.check_sound h
  exact wp_safe hP hV hf hv hreq n

/-- **Contracts inside functions.** If the checker accepts `P`, then no such run comes to a `prove`, a loop invariant or
a call whose contract is false. -/
theorem verified_claims {P : Prog} {cs : List Cert} (h : P.check cs = true) {f : Fn} (hf : f ∈ P)
    {vs : List Val} (hv : valsFit vs (tys f.params) = true) (hreq : f.req.holds (f.entry vs)) (n : Nat) :
    ¬ (runN P n (f.start vs)).broken P := by
  obtain ⟨hP, hV⟩ := Prog.check_sound h
  exact wp_claims hP hV hf hv hreq n

/-- **Total correctness.** If the checker accepts `P` and `f` has a measure, then every such run returns
after finitely many steps, with results that satisfy `ens`. -/
theorem verified_total {P : Prog} {cs : List Cert} (h : P.check cs = true) {f : Fn} (hf : f ∈ P)
    (hd : f.dec.isSome = true) {vs : List Val} (hv : valsFit vs (tys f.params) = true)
    (hreq : f.req.holds (f.entry vs)) :
    ∃ n rs, runN P n (f.start vs) = .done rs ∧ valsFit rs (tys f.rets) = true ∧ f.post vs rs := by
  obtain ⟨hP, hV⟩ := Prog.check_sound h
  exact wp_total hP hV hf hd hv hreq

end Troth
