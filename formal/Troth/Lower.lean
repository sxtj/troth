import Troth.Source
import Troth.Typing

/-!
# From source to core

`Prog.lower` turns a source program into a core program. Structs and tuples become one core variable for each
integer or array in them. A sum becomes a tag, which is 0 for a left value, followed by both sides, of which the one
that isn't there holds defaults. An expression that core doesn't have becomes statements. `Troth/LowerSound.lean`
proves that this keeps the meaning. `none` means that the program is ill-typed or not supported.
-/

namespace Troth

def AExp.reads (x : Var) : AExp → Bool
  | .lit _ => false
  | .var y => x == y
  | .bin _ _ _ a b => a.reads x || b.reads x
  | .cast _ _ a | .len a => a.reads x
  | .idx a i => a.reads x || i.reads x

/-- Can't fault. -/
def AExp.simple : AExp → Bool
  | .lit _ | .var _ => true
  | _ => false

/-- Can't fault, and doesn't read a variable from `n` on. -/
def AExp.before (n : Nat) : AExp → Bool
  | .lit _ => true
  | .var x => decide (x < n)
  | _ => false

/-- Whether the value isn't 0. -/
def AExp.truth : AExp → BExp
  | .lit n => .lit (n != 0)
  | .var x => .var x
  | e => .not (.cmp .eq e (.lit 0))

def Stmt.then : Stmt → Stmt → Stmt
  | .skip, t => t
  | s, .skip => s
  | s, t => .seq s t

/-- Makes room for `k` more quantifiers outside the innermost `c`. -/
def Term.shift (c k : Nat) : Term → Term
  | .lit n => .lit n
  | .var x => .var x
  | .bvar i => .bvar (if i < c then i else i + k)
  | .bin op a b => .bin op (a.shift c k) (b.shift c k)
  | .len a => .len (a.shift c k)
  | .sel a i => .sel (a.shift c k) (i.shift c k)
  | .upd a i v => .upd (a.shift c k) (i.shift c k) (v.shift c k)

def Form.shift (c k : Nat) : Form → Form
  | .lit b => .lit b
  | .cmp o a b => .cmp o (a.shift c k) (b.shift c k)
  | .aeq a b => .aeq (a.shift c k) (b.shift c k)
  | .perm a b => .perm (a.shift c k) (b.shift c k)
  | .hasTy t ty => .hasTy (t.shift c k) ty
  | .not p => .not (p.shift c k)
  | .and p q => .and (p.shift c k) (q.shift c k)
  | .or p q => .or (p.shift c k) (q.shift c k)
  | .imp p q => .imp (p.shift c k) (q.shift c k)
  | .all lo hi p => .all (lo.shift c k) (hi.shift c k) (p.shift (c + 1) k)

namespace Src

/-! ## Types -/

/-- The core types of the parts of a value. -/
def Ty.leaves : Ty → List Troth.Ty
  | .unit => []
  | .int lo hi => [.int lo hi]
  | .arr lo hi => [.arr lo hi]
  | .pair a b => a.leaves ++ b.leaves
  | .sum a b => .int 0 1 :: (a.leaves ++ b.leaves)

def Ty.width : Ty → Nat
  | .unit => 0
  | .int _ _ | .arr _ _ => 1
  | .pair a b => a.width + b.width
  | .sum a b => a.width + b.width + 1

/-- The same type, except for ranges. -/
def Ty.like : Ty → Ty → Bool
  | .unit, .unit | .int _ _, .int _ _ | .arr _ _, .arr _ _ => true
  | .pair a b, .pair c d | .sum a b, .sum c d => a.like c && b.like d
  | _, _ => false

/-- The type of a tuple. -/
def tupleTy : List Ty → Ty
  | [] => .unit
  | t :: ts => .pair t (tupleTy ts)

def Ty.nth : Ty → Nat → Option Ty
  | .pair a _, 0 => some a
  | .pair _ b, i + 1 => b.nth i
  | _, _ => none

/-- A tuple of integers. -/
def Ty.ints : Ty → Bool
  | .unit => true
  | .pair (.int _ _) t => t.ints
  | _ => false

def Prim.ty : Prim → Ty → Option Ty
  | .bin _ lo hi, _ | .cast lo hi, _ => some (.int lo hi)
  | .cmp _, _ | .not, _ => some (.int 0 1)
  | .len, _ => some (.int 0 maxLen)
  | .idx, .pair (.arr lo hi) _ => some (.int lo hi)
  | .idx, _ => none
  | .fill lo hi, _ | .collect lo hi, _ => some (.arr lo hi)
  | .pick is, t => tupleTy <$> is.mapM t.nth

/-! ## Specifications -/

/-- A value in a specification. A `bool` can be a formula or an integer. -/
inductive LVal where
  | unit
  | int (t : Term)
  | arr (t : Term)
  | bool (p : Form)
  | pair (a b : LVal)
  | inl (a : LVal)
  | inr (b : LVal)
  /-- `inl a` if `p`, and `inr b` otherwise. -/
  | sum (p : Form) (a b : LVal)
  deriving Inhabited

/-- Values under conditions. -/
inductive Cases where
  | one (v : LVal)
  | ite (p : Form) (a b : Cases)
  deriving Inhabited

def Cases.bind (k : LVal → Option Cases) : Cases → Option Cases
  | .one v => k v
  | .ite p a b => return .ite p (← a.bind k) (← b.bind k)

def LVal.form : LVal → Option Form
  | .bool p => some p
  | .int (.lit n) => some (.lit (n != 0))
  | .int t => some (.not (.cmp .eq t (.lit 0)))
  | _ => none

/-- One implication for each case. `gs` are the conditions around it, the innermost first. -/
def Cases.under (gs : List Form) : Cases → Option Form
  | .one v => v.form.map fun p => gs.foldl (fun q g => .imp g q) p
  | .ite p a b => return .and (← a.under (p :: gs)) (← b.under (.not p :: gs))

def Cases.form (c : Cases) : Option Form := c.under []

def LVal.shift (k : Nat) : LVal → LVal
  | .unit => .unit
  | .int t => .int (t.shift 0 k)
  | .arr t => .arr (t.shift 0 k)
  | .bool p => .bool (p.shift 0 k)
  | .pair a b => .pair (a.shift k) (b.shift k)
  | .inl a => .inl (a.shift k)
  | .inr b => .inr (b.shift k)
  | .sum p a b => .sum (p.shift 0 k) (a.shift k) (b.shift k)

def LVal.same : LVal → LVal → Option Form
  | .unit, .unit => some (.lit true)
  | .int a, .int b => some (.cmp .eq a b)
  | .arr a, .arr b => some (.aeq a b)
  | .bool p, .bool q => some (.and (.imp p q) (.imp q p))
  | .bool p, .int t | .int t, .bool p =>
    some (.and (.imp p (.cmp .eq t (.lit 1))) (.imp (.not p) (.cmp .eq t (.lit 0))))
  | .pair a b, .pair c d => return .and (← a.same c) (← b.same d)
  | .inl a, .inl c => a.same c
  | .inr b, .inr d => b.same d
  | .inl _, .inr _ | .inr _, .inl _ => some (.lit false)
  | .inl a, .sum q c _ => return .and q (← a.same c)
  | .inr b, .sum q _ d => return .and (.not q) (← b.same d)
  | .sum p a _, .inl c => return .and p (← a.same c)
  | .sum p _ b, .inr d => return .and (.not p) (← b.same d)
  | .sum p a b, .sum q c d =>
    return .and (.and (.imp p q) (.imp q p)) (.and (.imp p (← a.same c)) (.imp (.not p) (← b.same d)))
  | _, _ => none

/-- What stands for the names in a specification. -/
structure Scope where
  vars : List LVal
  old : List LVal
  result : Option LVal := none
  /-- The number of quantifiers around, inside the current specification function. -/
  depth : Nat := 0
  /-- Each with the number of quantifiers around the place where it was bound. -/
  args : List (Nat × LVal) := []

/-- Applies `k` to every value that `a` and `b` can have. -/
def both (a b : Option Cases) (k : LVal → LVal → Option Cases) : Option Cases := do
  (← a).bind fun v => do (← b).bind (k v)

def formula (p : Option Form) : Option Cases := p.map fun p => .one (.bool p)

def Spec.lower : Spec → Scope → Option Cases
  | .unit, _ => some (.one .unit)
  | .lit n, _ => some (.one (.int (.lit n)))
  | .var x, K => .one <$> K.vars[x]?
  | .old x, K => .one <$> K.old[x]?
  | .result, K => .one <$> K.result
  | .bound i, K => if i < K.depth then some (.one (.int (.bvar i))) else none
  | .arg i, K => K.args[i]?.map fun (d, v) => .one (v.shift (K.depth - d))
  | .pair a b, K => both (a.lower K) (b.lower K) fun v w => some (.one (.pair v w))
  | .fst a, K => do (← a.lower K).bind fun | .pair v _ => some (.one v) | _ => none
  | .snd a, K => do (← a.lower K).bind fun | .pair _ v => some (.one v) | _ => none
  | .inl a, K => do (← a.lower K).bind fun v => some (.one (.inl v))
  | .inr a, K => do (← a.lower K).bind fun v => some (.one (.inr v))
  | .case a p q, K => do (← a.lower K).bind fun
    | .inl v => p.lower { K with args := (K.depth, v) :: K.args }
    | .inr v => q.lower { K with args := (K.depth, v) :: K.args }
    | .sum c v w => do
      let left ← p.lower { K with args := (K.depth, v) :: K.args }
      let right ← q.lower { K with args := (K.depth, w) :: K.args }
      some (.ite c left right)
    | _ => none
  | .bin op a b, K => both (a.lower K) (b.lower K) fun
    | .int s, .int t => some (.one (.int (.bin op s t)))
    | _, _ => none
  | .len a, K => do (← a.lower K).bind fun | .arr t => some (.one (.int (.len t))) | _ => none
  | .idx a i, K => both (a.lower K) (i.lower K) fun
    | .arr s, .int t => some (.one (.int (.sel s t)))
    | _, _ => none
  | .cmp c a b, K => both (a.lower K) (b.lower K) fun
    | .int s, .int t => formula (some (.cmp c s t))
    | _, _ => none
  | .same a b, K => both (a.lower K) (b.lower K) fun v w => formula (v.same w)
  | .perm a b, K => both (a.lower K) (b.lower K) fun
    | .arr s, .arr t => formula (some (.perm s t))
    | _, _ => none
  | .not p, K => formula do some (.not (← (← p.lower K).form))
  | .and p q, K => formula do some (.and (← (← p.lower K).form) (← (← q.lower K).form))
  | .or p q, K => formula do some (.or (← (← p.lower K).form) (← (← q.lower K).form))
  | .imp p q, K => formula do some (.imp (← (← p.lower K).form) (← (← q.lower K).form))
  | .ite c a b, K => do some (.ite (← (← c.lower K).form) (← a.lower K) (← b.lower K))
  | .all lo hi p, K => do
    let body ← (← p.lower { K with depth := K.depth + 1 }).form
    both (lo.lower K) (hi.lower K) fun
      | .int s, .int t => formula (some (.all s t body))
      | _, _ => none
  | .app f a, K => do (← a.lower K).bind fun v => f.lower { vars := [], old := [], args := [(0, v)] }

def Spec.form (p : Spec) (K : Scope) : Option Form := do (← p.lower K).form

/-- A measure is an integer without conditions. -/
def Spec.term (s : Spec) (K : Scope) : Option Term :=
  match s.lower K with
  | some (.one (.int t)) => some t
  | _ => none

def optional {α β : Type} (f : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => (f a).map some

/-- The value of type `t` in the core variables from `b` on. -/
def LVal.ofVars (b : Var) : Ty → LVal
  | .unit => .unit
  | .int _ _ => .int (.var b)
  | .arr _ _ => .arr (.var b)
  | .pair s t => .pair (ofVars b s) (ofVars (b + s.width) t)
  | .sum s t => .sum (.cmp .eq (.var b) (.lit 0)) (ofVars (b + 1) s) (ofVars (b + 1 + s.width) t)

def valsFrom (b : Var) : List Ty → List LVal
  | [] => []
  | t :: ts => .ofVars b t :: valsFrom (b + t.width) ts

/-! ## Expressions without statements -/

structure Ctx where
  P : Prog
  /-- Types of the source variables. -/
  Γ : List Ty
  /-- The core variable where the source variables start. They stand one after the other. -/
  base : Nat
  ret : Ty
  /-- The variables of the `&mut` parameters, as one place. -/
  outs : Place
  scope : Scope

def widths (Γ : List Ty) : Nat := (Γ.map Ty.width).sum

/-- The core variables of source variable `x`, which has type `t`. -/
def Ctx.slots (C : Ctx) (x : Nat) (t : Ty) : List Var := List.range' (C.base + widths (C.Γ.take x)) t.width

def Exp.ty (C : Ctx) : Exp → Option Ty
  | .unit | .assign _ _ | .store _ _ | .loop _ _ _ _ | .assert _ | .prove _ => some .unit
  -- With 0, because a new variable of this type starts as 0.
  | .lit n => some (.int (min n 0) (max n 0))
  | .var x => C.Γ[x]?
  | .pair a b => return .pair (← a.ty C) (← b.ty C)
  | .fst a => match a.ty C with | some (.pair s _) => some s | _ => none
  | .snd a => match a.ty C with | some (.pair _ t) => some t | _ => none
  | .inl t a => return .sum (← a.ty C) t
  | .inr t a => return .sum t (← a.ty C)
  | .prim p a => do p.ty (← a.ty C)
  | .and a b | .or a b => match a.ty C, b.ty C with | some (.int _ _), some (.int _ _) => some (.int 0 1) | _, _ => none
  | .ite t _ _ _ | .ret t _ | .case t _ _ _ _ _ => some t
  | .seq _ b => b.ty C
  | .call f _ _ => (·.ret) <$> C.P[f]?
  | .at _ a => a.ty C

/-- An expression in core: one for each part of the value, or a condition. -/
inductive Code where
  | vals (es : List AExp)
  | cond (b : BExp)
  deriving Inhabited

def Code.cond? : Code → Option BExp
  | .cond b => some b
  | .vals [e] => some e.truth
  | _ => none

/-- Component `i` of a tuple of type `t` with the parts `es`. -/
def part (es : List AExp) : Ty → Nat → Option (List AExp)
  | .pair a _, 0 => some (es.take a.width)
  | .pair a b, i + 1 => part (es.drop a.width) b i
  | _, _ => none

/-- `es` are the parts of the operand, of type `t`. -/
def Prim.code (es : List AExp) (t : Ty) : Prim → Option Code
  | .bin op lo hi =>
    match es, t with
    | [a, b], .pair (.int _ _) (.int _ _) => some (.vals [.bin op lo hi a b])
    | _, _ => none
  | .cast lo hi =>
    match es, t with
    | [a], .int _ _ => some (.vals [.cast lo hi a])
    | _, _ => none
  | .cmp c =>
    match es, t with
    | [a, b], .pair (.int _ _) (.int _ _) => some (.cond (.cmp c a b))
    | _, _ => none
  | .not =>
    match es, t with
    | [a], .int _ _ => some (.cond (.not a.truth))
    | _, _ => none
  | .len =>
    match es, t with
    | [a], .arr _ _ => some (.vals [.len a])
    | _, _ => none
  | .idx =>
    match es, t with
    | [a, i], .pair (.arr _ _) (.int _ _) => some (.vals [.idx a i])
    | _, _ => none
  | .pick is => if es.all AExp.simple then (fun xs => .vals xs.flatten) <$> is.mapM (part es t) else none
  | .fill _ _ | .collect _ _ => none

/-- An expression that needs no statements. -/
def Exp.code (C : Ctx) : Exp → Option Code
  | .unit => some (.vals [])
  | .lit n => some (.vals [.lit n])
  | .var x => do some (.vals ((C.slots x (← C.Γ[x]?)).map .var))
  | .pair a b =>
    match a.code C, b.code C with
    | some (.vals es), some (.vals fs) => some (.vals (es ++ fs))
    | _, _ => none
  | .fst a =>
    match a.code C, a.ty C with
    | some (.vals es), some (.pair s _) => if es.all AExp.simple then some (.vals (es.take s.width)) else none
    | _, _ => none
  | .snd a =>
    match a.code C, a.ty C with
    | some (.vals es), some (.pair s _) => if es.all AExp.simple then some (.vals (es.drop s.width)) else none
    | _, _ => none
  | .prim p a =>
    match p, a.code C, a.ty C with
    | .not, some (.cond b), _ => some (.cond (.not b))
    | p, some (.vals es), some t => p.code es t
    | _, _, _ => none
  | .and a b => return .cond (.and (← (← a.code C).cond?) (← (← b.code C).cond?))
  | .or a b => return .cond (.or (← (← a.code C).cond?) (← (← b.code C).cond?))
  | .at _ a => a.code C
  | _ => none

/-! ## Statements -/

/-- The first free core variable, and the ones that were taken so far, the last one first. -/
structure Temps where
  next : Nat
  decls : List (Var × Troth.Ty)

def Temps.alloc (m : Temps) (t : Ty) : List Var × Temps :=
  let xs := List.range' m.next t.width
  (xs, { next := m.next + t.width, decls := (xs.zip t.leaves).reverse ++ m.decls })

/-- One by one, so no later expression may read what was assigned already. -/
def assigns (l : Nat) : List Var → List AExp → Option Stmt
  | [], [] => some .skip
  | x :: xs, e :: es => if es.all fun e => !e.reads x then (Stmt.assign l x e).then <$> assigns l xs es else none
  | _, _ => none

def Code.assign (l : Nat) (xs : List Var) : Code → Option Stmt
  | .vals es => assigns l xs es
  | .cond b => match xs with | [x] => some (.assignB l x b) | _ => none

/-- Elements `i`, `i + 1`, … of the array `x` take the values of `ys`. -/
def stores (l : Nat) (x : Var) (i : Nat) : List Var → Stmt
  | [] => .skip
  | y :: ys => (Stmt.store l x (.lit i) (.var y)).then (stores l x (i + 1) ys)

/-- Sets the variables to the defaults of these types. -/
def clear (l : Nat) : List Var → List Troth.Ty → Stmt
  | x :: xs, .int _ _ :: ts => (Stmt.assign l x (.lit 0)).then (clear l xs ts)
  | x :: xs, .arr _ _ :: ts => (Stmt.fill l x (.lit 0) (.lit 0)).then (clear l xs ts)
  | _, _ => .skip

/-- Applies `p` to the variables `ys`, which hold a value of type `t`, and puts the result in `xs`. -/
def Prim.stmt (l : Nat) (ys : List Var) (t : Ty) (xs : List Var) (p : Prim) : Option Stmt :=
  match p with
  | .fill _ _ =>
    match ys, t, xs with
    | [e, n], .pair (.int _ _) (.int _ _), [x] => some (.fill l x (.var e) (.cast 0 maxLen (.var n)))
    | _, _, _ => none
  | .collect _ _ =>
    match ys, xs with
    | y :: ys, [x] =>
      if t.ints && !(y :: ys).contains x && decide (ys.length < maxLen) then
        some ((Stmt.fill l x (.var y) (.lit (ys.length + 1))).then (stores l x 1 ys))
      else none
    | _, _ => none
  | p => do (← p.code (ys.map .var) t).assign l xs

/-- The core variables of a place, and its type. An element has none of its own. -/
def Place.slots (C : Ctx) : Place → Option (List Var × Ty)
  | .unit => some ([], .unit)
  | .var x => do let t ← C.Γ[x]?; some (C.slots x t, t)
  | .fst p =>
    match p.slots C with
    | some (xs, .pair a _) => if distinct xs then some (xs.take a.width, a) else none
    | _ => none
  | .snd p =>
    match p.slots C with
    | some (xs, .pair a b) => if distinct xs then some (xs.drop a.width, b) else none
    | _ => none
  | .pair p q => do
    let (xs, a) ← p.slots C
    let (ys, b) ← q.slots C
    some (xs ++ ys, .pair a b)
  | .elem _ _ => none

/-- An element of an array that a call changes, as core variables. It is in `tmp` during the call. -/
structure Lent where
  arr : Var
  idx : Var
  tmp : Var

/-- The core variables that a call assigns for its places, and their type. Those for elements are new. Everything else
keeps its variables. -/
def Place.lend (C : Ctx) : Place → Temps → Option (List Var × Ty × List Lent × Temps)
  | .elem p i, m =>
    match p.slots C, (Place.var i).slots C with
    | some ([a], .arr lo hi), some ([x], .int _ _) =>
      some ([m.next], .int lo hi, [⟨a, x, m.next⟩], (m.alloc (.int lo hi)).2)
    | _, _ => none
  | .pair p q, m => do
    let (xs, a, us, m) ← p.lend C m
    let (ys, b, vs, m) ← q.lend C m
    some (xs ++ ys, .pair a b, us ++ vs, m)
  | p, m => do
    let (xs, t) ← p.slots C
    some (xs, t, [], m)

/-- Copies the elements. An index out of bounds is a fault. -/
def takeOut (l : Nat) : List Lent → Stmt
  | [] => .skip
  | u :: us => (Stmt.assign l u.tmp (.idx (.var u.arr) (.var u.idx))).then (takeOut l us)

/-- Asserts that these source variables, which are integers, have different values. -/
def differ (C : Ctx) (l : Nat) : List (Nat × Nat) → Stmt
  | [] => .skip
  | (i, j) :: r =>
    let slot := fun x => AExp.var (C.base + widths (C.Γ.take x))
    (Stmt.assert l (.not (.cmp .eq (slot i) (slot j)))).then (differ C l r)

/-- Copies the elements back. -/
def putBack (l : Nat) : List Lent → Stmt
  | [] => .skip
  | u :: us => (Stmt.store l u.arr (.var u.idx) (.var u.tmp)).then (putBack l us)

/-- The source position of the value, if `l` is the one of the code around it. -/
def Exp.label (l : Nat) : Exp → Nat
  | .at l a => a.label l
  | .seq _ b => b.label l
  | _ => l

abbrev Low := Ty → List Var → Temps → Option (Stmt × Temps)

/-- Puts the value in new variables. -/
def atoms (C : Ctx) (a : Exp) (low : Low) (m : Temps) : Option (Stmt × List Var × Ty × Temps) := do
  let t ← a.ty C
  let (s, m') ← low t (m.alloc t).1 (m.alloc t).2
  some (s, (m.alloc t).1, t, m')

/-- As expressions, after the statement. -/
def operand (C : Ctx) (a : Exp) (low : Low) (m : Temps) : Option (Stmt × List AExp × Ty × Temps) :=
  match a.code C, a.ty C with
  | some (.vals es), some t => some (.skip, es, t, m)
  | _, _ => do
    let (s, xs, t, m) ← atoms C a low m
    some (s, xs.map .var, t, m)

/-- The arguments by value of a call with these places. If there are elements, the arguments are put in variables, because
a fault in one of them comes before an index of a place that is out of bounds. -/
def arguments (C : Ctx) (a : Exp) (low : Low) (p : Place) (m : Temps) : Option (Stmt × List AExp × Ty × Temps) :=
  if p.parts.any fun | .elem _ _ => true | _ => false then do
    let (s, xs, t, m) ← atoms C a low m
    some (s, xs.map .var, t, m)
  else operand C a low m

/-- As a condition, after the statement. -/
def condition (C : Ctx) (a : Exp) (low : Low) (m : Temps) : Option (Stmt × BExp × Temps) :=
  match a.ty C with
  | some (.int _ _) =>
    match (a.code C).bind Code.cond? with
    | some b => some (.skip, b, m)
    | none => do
      match ← atoms C a low m with
      | (s, [x], _, m) => some (s, .var x, m)
      | _ => none
  | _ => none

/-- Code that puts the value of an expression in `xs`, as a value of type `t`. The label is `l`. -/
def Exp.lower (C : Ctx) (e : Exp) (l : Nat) (t : Ty) (xs : List Var) (m : Temps) : Option (Stmt × Temps) :=
  match (do if (← e.ty C).like t then (← e.code C).assign (e.label l) xs else none) with
  | some s => some (s, m)
  | none =>
    match e with
    | .at l a => a.lower C l t xs m
    | .pair a b =>
      match t with
      | .pair ta tb => do
        let (s, m) ← a.lower C l ta (xs.take ta.width) m
        let (r, m) ← b.lower C l tb (xs.drop ta.width) m
        some (s.then r, m)
      | _ => none
    | .fst a => do
      match ← atoms C a (a.lower C l) m with
      | (s, ys, .pair ta _, m) =>
        if ta.like t then some (s.then (← assigns l xs ((ys.take ta.width).map .var)), m) else none
      | _ => none
    | .snd a => do
      match ← atoms C a (a.lower C l) m with
      | (s, ys, .pair ta tb, m) =>
        if tb.like t then some (s.then (← assigns l xs ((ys.drop ta.width).map .var)), m) else none
      | _ => none
    | .inl _ a =>
      match t, xs with
      | .sum ta tb, x :: xs => do
        let (s, m) ← a.lower C l ta (xs.take ta.width) m
        some (s.then ((Stmt.assign l x (.lit 0)).then (clear l (xs.drop ta.width) tb.leaves)), m)
      | _, _ => none
    | .inr _ a =>
      match t, xs with
      | .sum ta tb, x :: xs => do
        let (s, m) ← a.lower C l tb (xs.drop ta.width) m
        some (s.then ((Stmt.assign l x (.lit 1)).then (clear l (xs.take ta.width) ta.leaves)), m)
      | _, _ => none
    | .case _ e p q a b => do
      match ← operand C e (e.lower C l) m, p.slots C, q.slots C with
      | (s, y :: ys, .sum ta tb, m), some (ps, tp), some (qs, tq) =>
        if (y :: ys).all AExp.simple && ta.like tp && tb.like tq then
          let left ← assigns l ps (ys.take ta.width)
          let right ← assigns l qs (ys.drop ta.width)
          let (r, m) ← a.lower C l t xs m
          let (r', m) ← b.lower C l t xs m
          some (s.then (.ite (e.label l) (.cmp .eq y (.lit 0)) (left.then r) (right.then r')), m)
        else none
      | _, _, _ => none
    | .prim p a => do
      let (s, ys, ta, m) ← atoms C a (a.lower C l) m
      if (← p.ty ta).like t then some (s.then (← p.stmt l ys ta xs), m) else none
    | .and a b =>
      match t, xs with
      | .int _ _, [x] => do
        let (s, c, m) ← condition C a (a.lower C l) m
        let (r, d, m) ← condition C b (b.lower C l) m
        some (s.then (.ite (a.label l) c (r.then (.assignB (b.label l) x d)) (.assignB l x (.lit false))), m)
      | _, _ => none
    | .or a b =>
      match t, xs with
      | .int _ _, [x] => do
        let (s, c, m) ← condition C a (a.lower C l) m
        let (r, d, m) ← condition C b (b.lower C l) m
        some (s.then (.ite (a.label l) c (.assignB l x (.lit true)) (r.then (.assignB (b.label l) x d))), m)
      | _, _ => none
    | .ite _ c a b => do
      let (s, test, m) ← condition C c (c.lower C l) m
      let (r, m) ← a.lower C l t xs m
      let (r', m) ← b.lower C l t xs m
      some (s.then (.ite (c.label l) test r r'), m)
    | .seq a b => do
      let (s, _, _, m) ← atoms C a (a.lower C l) m
      let (r, m) ← b.lower C l t xs m
      some (s.then r, m)
    | .assign p a =>
      match t, p.slots C with
      | .unit, some (ys, tp) =>
        match (do if (← a.ty C).like tp then (← a.code C).assign l ys else none) with
        | some s => some (s, m)
        | none => do
          let (s, zs, ta, m) ← atoms C a (a.lower C l) m
          if ta.like tp then some (s.then (← assigns l ys (zs.map .var)), m) else none
      | _, _ => none
    | .store p a =>
      match t, p.slots C with
      | .unit, some ([y], .arr _ _) => do
        match ← operand C a (a.lower C l) m with
        | (s, [i, v], .pair (.int _ _) (.int _ _), m) => some (s.then (.store l y i v), m)
        | _ => none
      | _, _ => none
    | .loop c inv dec body =>
      match t with
      | .unit => do
        let (.skip, c, m) ← condition C c (fun _ _ _ => none) m | none
        let (s, _, _, m) ← atoms C body (body.lower C l) m
        some (.while l c (← inv.form C.scope) (← optional (·.term C.scope) dec) s, m)
      | _ => none
    | .ret _ a => do
      let (s, es, ta, m) ← operand C a (a.lower C l) m
      let (ys, _) ← C.outs.slots C
      if ta.like C.ret then some (s.then (.ret l (es ++ ys.map .var)), m) else none
    | .assert c =>
      match t with
      | .unit => do
        let (s, c, m) ← condition C c (c.lower C l) m
        some (s.then (.assert l c), m)
      | _ => none
    | .prove p =>
      match t with
      | .unit => return (.prove l (← p.form C.scope), m)
      | _ => none
    | .call f a p => do
      let fd ← C.P[f]?
      let (s, es, ta, m) ← arguments C a (a.lower C l) p m
      let (ys, tp, us, m') ← p.lend C m
      -- What comes after `apart` is always true if that is. Checking it is easier than proving it.
      if ta.like (tupleTy (fd.params.take fd.vals)) && tp == tupleTy fd.refs && fd.ret.like t && apart p.parts &&
          us.all (fun u => !ys.contains u.arr && !ys.contains u.idx) &&
          (us.isEmpty || es.all (·.before m.next)) then
        let call := (Stmt.call l (xs ++ ys) f (es ++ ys.map .var)).then (putBack l us)
        some (s.then ((takeOut l us).then ((differ C l (clashes p.parts)).then call)), m')
      else none
    | .unit | .lit _ | .var _ => none

/-! ## Functions

The parameters come first, then the results, the source variables and at last what `Exp.lower` adds. The
parameters keep their values. The body works on copies. The final values of the `&mut` parameters are results too, after
the parts of the value that the function returns.
-/

/-- The variables from `x` on as one place, for so many of them. -/
def Place.vars (x : Nat) : Nat → Place
  | 0 => .unit
  | n + 1 => .pair (.var x) (vars (x + 1) n)

/-- `requires` and the measure see the parameters. -/
def Fn.scope (f : Fn) : Scope := { vars := valsFrom 0 f.params, old := valsFrom 0 f.params }

/-- `ensures` sees the results too, which start at core variable `n`. -/
def Fn.scopeAfter (f : Fn) (n : Nat) : Scope :=
  { vars := (valsFrom 0 f.params).take f.vals ++ valsFrom (n + f.ret.width) f.refs, old := valsFrom 0 f.params,
    result := some (.ofVars n f.ret) }

/-- Types of the results. -/
def Fn.rets (f : Fn) : List Troth.Ty := f.ret.leaves ++ f.refs.flatMap Ty.leaves

def Fn.lower (P : Prog) (f : Fn) : Option Troth.Fn := do
  let n := widths f.params
  let base := n + f.rets.length
  let Γ := f.params ++ f.locals
  let C : Ctx := { P, Γ, base, ret := f.ret, outs := .vars f.vals f.refs.length,
                   scope := { vars := valsFrom base Γ, old := valsFrom 0 f.params } }
  let (s, es, t, m) ← operand C f.body (f.body.lower C 0) { next := base + widths Γ, decls := [] }
  let (ys, to) ← C.outs.slots C
  if t.like f.ret && to == tupleTy f.refs then
    let copy ← assigns 0 (List.range' base n) ((List.range' 0 n).map .var)
    some {
      name := f.name
      params := (List.range' 0 n).zip (f.params.flatMap Ty.leaves)
      locals := (List.range' base (widths Γ)).zip (Γ.flatMap Ty.leaves) ++ m.decls.reverse
      rets := (List.range' n f.rets.length).zip f.rets
      req := ← f.req.form f.scope
      ens := ← f.ens.form (f.scopeAfter n)
      dec := ← optional (fun (r, d) => (d.term f.scope).map (r, ·)) f.dec
      body := copy.then (s.then (.ret (f.body.label 0) (es ++ ys.map .var))) }
  else none

def Prog.lower (P : Prog) : Option Troth.Prog := P.mapM (Fn.lower P)

end Src
end Troth
