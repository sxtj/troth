/-!
# Troth Core: programs

The normative definition of programs. The surface compiler lowers to this language; everything
that is proved in this development is proved about programs in this language.
-/

namespace Troth

abbrev Var := Nat

/-- Types are integer ranges, or arrays of integers in a range. `bool` is `int 0 1`. -/
inductive Ty where
  | int (lo hi : Int)
  | arr (lo hi : Int)
  deriving Repr, DecidableEq, Inhabited

inductive Op where
  | add | sub | mul | div | mod
  deriving Repr, DecidableEq, Inhabited, Ord

inductive Cmp where
  | le | lt | eq
  deriving Repr, DecidableEq, Inhabited

/-- Executable value expressions. Arithmetic is checked against the range `[lo, hi]`. -/
inductive AExp where
  | lit (n : Int)
  | var (x : Var)
  | bin (op : Op) (lo hi : Int) (a b : AExp)
  | cast (lo hi : Int) (a : AExp)
  | len (a : AExp)
  | idx (a i : AExp)
  deriving Repr, DecidableEq, Inhabited

/-- Executable conditions. `and` and `or` short-circuit. -/
inductive BExp where
  | lit (b : Bool)
  | var (x : Var)
  | cmp (c : Cmp) (a b : AExp)
  | not (a : BExp)
  | and (a b : BExp)
  | or (a b : BExp)
  deriving Repr, DecidableEq, Inhabited

/-- Logical terms. Total: they never fault, and integers are unbounded. -/
inductive Term where
  | lit (n : Int)
  | var (x : Var)
  /-- A variable bound by `Form.all`, as a de Bruijn index. -/
  | bvar (i : Nat)
  | bin (op : Op) (a b : Term)
  | len (a : Term)
  | sel (a i : Term)
  | upd (a i v : Term)
  deriving Repr, DecidableEq, Inhabited, Ord

/-- Logical formulas. Every quantifier is bounded, so every formula is decidable. -/
inductive Form where
  | lit (b : Bool)
  | cmp (c : Cmp) (a b : Term)
  /-- Equality of arrays. -/
  | aeq (a b : Term)
  /-- One table is a rearrangement of the rows of the other. A table is a list of arrays, its columns. An array is a table with one
  column. See `columnRows`. -/
  | perm (as bs : List Term)
  | hasTy (t : Term) (ty : Ty)
  | not (p : Form)
  | and (p q : Form)
  | or (p q : Form)
  | imp (p q : Form)
  /-- `∀ k, lo ≤ k < hi → p`, where `k` is `bvar 0` in `p`. -/
  | all (lo hi : Term) (p : Form)
  deriving Repr, DecidableEq, Inhabited

/-- `lbl` identifies the source position; it has no semantics. -/
inductive Stmt where
  | skip
  | assign (lbl : Nat) (x : Var) (e : AExp)
  | assignB (lbl : Nat) (x : Var) (b : BExp)
  | store (lbl : Nat) (a : Var) (i e : AExp)
  /-- `a` becomes a new array: `n` copies of `e`. -/
  | fill (lbl : Nat) (a : Var) (e n : AExp)
  | seq (s t : Stmt)
  | ite (lbl : Nat) (b : BExp) (s t : Stmt)
  /-- `dec` is a measure that every iteration must decrease. Without one, the loop may run forever. -/
  | while (lbl : Nat) (b : BExp) (inv : Form) (dec : Option Term) (body : Stmt)
  /-- Checked at run time, and must be proved when verifying. -/
  | assert (lbl : Nat) (b : BExp)
  /-- Ghost: no run-time effect; must be proved when verifying, then may be assumed. -/
  | prove (lbl : Nat) (p : Form)
  | call (lbl : Nat) (xs : List Var) (f : Nat) (args : List AExp)
  | ret (lbl : Nat) (es : List AExp)
  deriving Repr, DecidableEq, Inhabited

/-- `req` may mention parameters. `ens` may mention parameters, meaning their values on
entry, and `rets`. `rets` name the results in `ens` only. -/
structure Fn where
  name : String
  params : List (Var × Ty)
  locals : List (Var × Ty)
  rets : List (Var × Ty)
  req : Form
  ens : Form
  /-- `(rank, measure)` claims that the function always returns. A call must go to a function that
  makes the same claim, with a lower rank, or with the same rank and a smaller measure. -/
  dec : Option (Nat × Term)
  body : Stmt
  deriving Repr, Inhabited

/-- Functions are referred to by position. -/
abbrev Prog := List Fn

end Troth
