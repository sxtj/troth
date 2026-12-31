import Troth.Syntax

/-!
# Troth Core: dynamic semantics

A deterministic small-step machine with an explicit continuation. It is executable, so the
same definition is used in the theorems and as the oracle for differential tests.
-/

namespace Troth

inductive Val where
  | int (n : Int)
  | arr (xs : List Int)
  deriving Repr, DecidableEq, Inhabited

/-- Largest length of an array, as in Rust: `isize::MAX`. -/
def maxLen : Nat := 9223372036854775807

def inRange (lo hi n : Int) : Bool := decide (lo ≤ n) && decide (n ≤ hi)

def Val.hasTy : Val → Ty → Bool
  | .int n, .int lo hi => inRange lo hi n
  | .arr xs, .arr lo hi => decide (xs.length ≤ maxLen) && xs.all (inRange lo hi)
  | _, _ => false

/-! ## Stores -/

abbrev Store := List (Var × Val)

def Store.get : Store → Var → Val
  | [], _ => .int 0
  | (y, v) :: r, x => if x = y then v else Store.get r x

def Store.set : Store → Var → Val → Store
  | [], x, v => [(x, v)]
  | (y, w) :: r, x, v => if x = y then (y, v) :: r else (y, w) :: Store.set r x v

def Store.setMany : Store → List Var → List Val → Store
  | σ, x :: xs, v :: vs => Store.setMany (σ.set x v) xs vs
  | σ, _, _ => σ

/-! ## Evaluation -/

inductive Fault where
  | overflow | divZero | bounds | assert
  /-- Control reached the end of a function body without `ret`. -/
  | noReturn
  /-- Ill-typed. The type safety theorem says that a type-checked program never gets here. -/
  | stuck
  deriving Repr, DecidableEq, Inhabited

abbrev Res := Except Fault

/-- Division and remainder truncate toward zero, as in Rust. -/
def Op.eval : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => Int.tdiv a b
  | .mod, a, b => Int.tmod a b

def Op.isDiv : Op → Bool
  | .div | .mod => true
  | _ => false

def Cmp.eval : Cmp → Int → Int → Bool
  | .le, a, b => decide (a ≤ b)
  | .lt, a, b => decide (a < b)
  | .eq, a, b => decide (a = b)

/-- Element `i`, or 0 outside the array. -/
def getI (xs : List Int) (i : Int) : Int :=
  if i < 0 then 0 else xs.getD i.toNat 0

/-- Replace element `i`; no change outside the array. -/
def setI (xs : List Int) (i v : Int) : List Int :=
  if i < 0 then xs else xs.set i.toNat v

def inBounds (xs : List Int) (i : Int) : Bool := decide (0 ≤ i) && decide (i < xs.length)

def Res.int : Res Val → Res Int
  | .ok (.int n) => .ok n
  | .ok _ => .error .stuck
  | .error f => .error f

def Res.arr : Res Val → Res (List Int)
  | .ok (.arr xs) => .ok xs
  | .ok _ => .error .stuck
  | .error f => .error f

/-- Operands are evaluated left to right. The remainder checks the quotient's range too, as
Rust does for `MIN % -1`. -/
def AExp.eval (σ : Store) : AExp → Res Val
  | .lit n => .ok (.int n)
  | .var x => .ok (σ.get x)
  | .bin op lo hi a b => do
    let m ← (a.eval σ).int
    let n ← (b.eval σ).int
    if op.isDiv && n == 0 then .error .divZero
    else if op.isDiv && !inRange lo hi (Int.tdiv m n) then .error .overflow
    else if inRange lo hi (op.eval m n) then .ok (.int (op.eval m n))
    else .error .overflow
  | .cast lo hi a => do
    let n ← (a.eval σ).int
    if inRange lo hi n then .ok (.int n) else .error .overflow
  | .len a => do
    let xs ← (a.eval σ).arr
    .ok (.int xs.length)
  | .idx a i => do
    let xs ← (a.eval σ).arr
    let n ← (i.eval σ).int
    if inBounds xs n then .ok (.int (getI xs n)) else .error .bounds

def BExp.eval (σ : Store) : BExp → Res Bool
  | .lit b => .ok b
  | .var x => do
    let n ← Res.int (.ok (σ.get x))
    .ok (n != 0)
  | .cmp c a b => do
    let m ← (a.eval σ).int
    let n ← (b.eval σ).int
    .ok (c.eval m n)
  | .not a => do
    let x ← a.eval σ
    .ok (!x)
  | .and a b => do
    let x ← a.eval σ
    if x then b.eval σ else .ok false
  | .or a b => do
    let x ← a.eval σ
    if x then .ok true else b.eval σ

def evalArgs (σ : Store) : List AExp → Res (List Val)
  | [] => .ok []
  | e :: es => do
    let v ← e.eval σ
    let vs ← evalArgs σ es
    .ok (v :: vs)

/-! ## The machine -/

inductive Kont where
  | stop
  | seq (s : Stmt) (k : Kont)
  /-- Return to a caller: assign the results to `xs` in the caller's store `σ`. -/
  | frame (xs : List Var) (σ : Store) (k : Kont)
  deriving Repr, Inhabited

inductive Config where
  | run (s : Stmt) (k : Kont) (σ : Store)
  | done (vs : List Val)
  | fault (f : Fault)
  deriving Repr, Inhabited

def Ty.default : Ty → Val
  | .int _ _ => .int 0
  | .arr _ _ => .arr []

/-- The store on entry: parameters, then locals set to their type's default. -/
def Fn.entry (f : Fn) (vs : List Val) : Store :=
  (Store.setMany [] (f.locals.map (·.1)) (f.locals.map (·.2.default))).setMany
    (f.params.map (·.1)) vs

def unwind (vs : List Val) : Kont → Config
  | .stop => .done vs
  | .seq _ k => unwind vs k
  | .frame xs σ k => if xs.length = vs.length then .run .skip k (σ.setMany xs vs) else .fault .stuck

def step (P : Prog) : Config → Config
  | .run s k σ =>
    match s with
    | .skip =>
      match k with
      | .seq t k => .run t k σ
      | _ => .fault .noReturn
    | .assign _ x e =>
      match e.eval σ with
      | .ok v => .run .skip k (σ.set x v)
      | .error f => .fault f
    | .assignB _ x b =>
      match b.eval σ with
      | .ok v => .run .skip k (σ.set x (.int (if v then 1 else 0)))
      | .error f => .fault f
    | .store _ a i e =>
      match (i.eval σ).int with
      | .error f => .fault f
      | .ok n =>
        match (e.eval σ).int with
        | .error f => .fault f
        | .ok v =>
          match σ.get a with
          | .arr xs => if inBounds xs n then .run .skip k (σ.set a (.arr (setI xs n v))) else .fault .bounds
          | _ => .fault .stuck
    | .fill _ a e i =>
      match (e.eval σ).int with
      | .error f => .fault f
      | .ok v =>
        match (i.eval σ).int with
        | .error f => .fault f
        | .ok n => .run .skip k (σ.set a (.arr (List.replicate n.toNat v)))
    | .seq s t => .run s (.seq t k) σ
    | .ite _ b s t =>
      match b.eval σ with
      | .ok true => .run s k σ
      | .ok false => .run t k σ
      | .error f => .fault f
    | .while l b inv dec body =>
      match b.eval σ with
      | .ok true => .run body (.seq (.while l b inv dec body) k) σ
      | .ok false => .run .skip k σ
      | .error f => .fault f
    | .assert _ b =>
      match b.eval σ with
      | .ok true => .run .skip k σ
      | .ok false => .fault .assert
      | .error f => .fault f
    | .prove _ _ => .run .skip k σ
    | .call _ xs f args =>
      match evalArgs σ args, P[f]? with
      | .error e, _ => .fault e
      | .ok _, none => .fault .stuck
      | .ok vs, some fd =>
        if vs.length = fd.params.length then .run fd.body (.frame xs σ k) (fd.entry vs) else .fault .stuck
    | .ret _ es =>
      match evalArgs σ es with
      | .ok vs => unwind vs k
      | .error f => .fault f
  | c => c

def runN (P : Prog) : Nat → Config → Config
  | 0, c => c
  | n + 1, c => runN P n (step P c)

/-! ## Meaning of logical terms and formulas -/

def Val.toInt : Val → Int
  | .int n => n
  | .arr _ => 0

def Val.toArr : Val → List Int
  | .int _ => []
  | .arr xs => xs

/-- `α` gives the free variables and `ρ` the bound ones, innermost first. -/
def Term.eval (α : Var → Val) (ρ : List Int) : Term → Val
  | .lit n => .int n
  | .var x => α x
  | .bvar i => .int (ρ.getD i 0)
  | .bin op a b => .int (op.eval (a.eval α ρ).toInt (b.eval α ρ).toInt)
  | .len a => .int (a.eval α ρ).toArr.length
  | .sel a i => .int (getI (a.eval α ρ).toArr (i.eval α ρ).toInt)
  | .upd a i v => .arr (setI (a.eval α ρ).toArr (i.eval α ρ).toInt (v.eval α ρ).toInt)

/-- `f` holds of every integer in `[lo, hi)`. -/
def allInRange (lo hi : Int) (f : Int → Bool) : Bool :=
  (List.range (hi - lo).toNat).all fun (k : Nat) => f (lo + k)

/-- The rows of a table with these columns. The first column says how many there are. Where another one is shorter, there is 0. -/
def columnRows (cs : List (List Int)) : List (List Int) :=
  (List.range (cs.headD []).length).map fun i => cs.map (·.getD i 0)

def Form.eval (α : Var → Val) (ρ : List Int) : Form → Bool
  | .lit b => b
  | .cmp c a b => c.eval (a.eval α ρ).toInt (b.eval α ρ).toInt
  | .aeq a b => decide ((a.eval α ρ).toArr = (b.eval α ρ).toArr)
  | .perm as bs =>
    decide ((columnRows (as.map fun a => (a.eval α ρ).toArr)).Perm (columnRows (bs.map fun b => (b.eval α ρ).toArr)))
  | .hasTy t ty => (t.eval α ρ).hasTy ty
  | .not p => !p.eval α ρ
  | .and p q => p.eval α ρ && q.eval α ρ
  | .or p q => p.eval α ρ || q.eval α ρ
  | .imp p q => !p.eval α ρ || q.eval α ρ
  | .all lo hi p =>
    allInRange (lo.eval α ρ).toInt (hi.eval α ρ).toInt fun k => p.eval α (k :: ρ)

/-- A contract clause, evaluated in a store. -/
def Form.holds (p : Form) (σ : Store) : Prop := p.eval σ.get [] = true

end Troth
