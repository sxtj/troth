import Troth.Semantics

/-!
# Troth source programs

What a Troth program means, before it is lowered to core. The front end reads the text, resolves names and
types, and prints the tree that is defined here. Everything that a program does or claims is defined by
`Src.runFn` and `Src.Spec.eval`.

Structs and tuples are nested pairs that end in `unit`: `(a, b)` is `pair a (pair b unit)`. An array holds integers or, as
`rows`, structs, tuples and enums of them. An enum is a tree of
sums, with the tuple of the fields of one variant at each leaf: `A`, `B`, `C` and `D` are `sum (sum A B) (sum C D)`. A
`bool` is an integer that is 0 or 1.
-/

namespace Troth.Src

/-- Integers and array elements have an inclusive range. -/
inductive Ty where
  | unit
  | int (lo hi : Int)
  | arr (lo hi : Int)
  | pair (a b : Ty)
  /-- Either an `a` or a `b`. -/
  | sum (a b : Ty)
  /-- An array of structs, tuples or enums of type `t`. The lowering only accepts a `t` that is made of integers. -/
  | rows (t : Ty)
  deriving Repr, DecidableEq, Inhabited

/-- An element of an array of structs, which has only integers in it. -/
inductive Elem where
  | unit
  | int (n : Int)
  | pair (a b : Elem)
  | inl (a : Elem)
  | inr (b : Elem)
  deriving Repr, DecidableEq, Inhabited

inductive Val where
  | unit
  | int (n : Int)
  | arr (xs : List Int)
  | pair (a b : Val)
  | inl (a : Val)
  | inr (b : Val)
  | rows (xs : List Elem)
  deriving Repr, DecidableEq, Inhabited

def Elem.val : Elem → Val
  | .unit => .unit
  | .int n => .int n
  | .pair a b => .pair a.val b.val
  | .inl a => .inl a.val
  | .inr b => .inr b.val

def Val.elem : Val → Elem
  | .int n => .int n
  | .pair a b => .pair a.elem b.elem
  | .inl a => .inl a.elem
  | .inr b => .inr b.elem
  | _ => .unit

/-- What an index outside an array of structs gives in a specification: 0 for each integer, and a left value for a sum. -/
def Ty.zero : Ty → Elem
  | .int _ _ => .int 0
  | .pair a b => .pair a.zero b.zero
  | .sum a _ => .inl a.zero
  | _ => .unit

def Elem.hasTy : Elem → Ty → Bool
  | .unit, .unit => true
  | .int n, .int lo hi => inRange lo hi n
  | .pair v w, .pair a b => v.hasTy a && w.hasTy b
  | .inl v, .sum a _ => v.hasTy a
  | .inr w, .sum _ b => w.hasTy b
  | _, _ => false

def Val.hasTy : Val → Ty → Bool
  | .unit, .unit => true
  | .int n, .int lo hi => inRange lo hi n
  | .arr xs, .arr lo hi => decide (xs.length ≤ maxLen) && xs.all (inRange lo hi)
  | .pair v w, .pair a b => v.hasTy a && w.hasTy b
  | .inl v, .sum a _ => v.hasTy a
  | .inr v, .sum _ b => v.hasTy b
  | .rows xs, .rows t => decide (xs.length ≤ maxLen) && xs.all (·.hasTy t)
  | _, _ => false

/-- What a variable holds before the program gives it a value. -/
def Ty.default : Ty → Val
  | .unit => .unit
  | .int _ _ => .int 0
  | .arr _ _ => .arr []
  | .pair a b => .pair a.default b.default
  | .sum a _ => .inl a.default
  | .rows _ => .rows []

def ofBool (b : Bool) : Val := .int (if b then 1 else 0)

/-- As a condition. Anything but an integer is ill-typed. -/
def Val.truth? : Val → Option Bool
  | .int n => some (n != 0)
  | _ => none

def Val.fst : Val → Val
  | .pair a _ => a
  | _ => .unit

def Val.snd : Val → Val
  | .pair _ b => b
  | _ => .unit

/-- Component `i` of a tuple. -/
def Val.nth : Val → Nat → Val
  | .pair a _, 0 => a
  | .pair _ b, i + 1 => b.nth i
  | _, _ => .unit

/-- The components of a tuple. -/
def Val.comps : Val → List Val
  | .pair a b => a :: b.comps
  | _ => []

def tuple : List Val → Val
  | [] => .unit
  | v :: vs => .pair v (tuple vs)

def Val.toInt : Val → Int
  | .int n => n
  | _ => 0

def Val.toArr : Val → List Int
  | .arr xs => xs
  | _ => []

def Val.toRows : Val → List Elem
  | .rows xs => xs
  | _ => []

/-- Element `i`, if there is one. -/
def rowAt (xs : List Elem) (i : Int) : Option Elem := if i < 0 then none else xs[i.toNat]?

/-- The element with `w` in place of the part at `way`, where `false` is `fst` and `true` is `snd`. -/
def Elem.put (w : Elem) : List Bool → Elem → Elem
  | [], _ => w
  | false :: way, .pair a b => .pair (Elem.put w way a) b
  | true :: way, .pair a b => .pair a (Elem.put w way b)
  | _, x => x

/-- The part at `way`. -/
def Elem.part : List Bool → Elem → Elem
  | false :: way, .pair a _ => a.part way
  | true :: way, .pair _ b => b.part way
  | _, x => x

/-- The components of a tuple of integers. -/
def Val.ints? : Val → Option (List Int)
  | .unit => some []
  | .pair (.int n) r => (n :: ·) <$> r.ints?
  | _ => none

/-! ## Primitive operations

Each takes one value. Two operands are a pair. `none` means that the operand is ill-typed.
-/

inductive Prim where
  /-- Arithmetic on `(a, b)` whose result must be between `lo` and `hi`. -/
  | bin (op : Op) (lo hi : Int)
  | cast (lo hi : Int)
  /-- Comparison of integers `(a, b)`. -/
  | cmp (c : Cmp)
  | not
  | len
  /-- `(a, i)` is `a[i]`. -/
  | idx
  /-- `(e, n)` is an array of `n` copies of `e`. Its elements have the range `[lo, hi]`. -/
  | fill (lo hi : Int)
  /-- An array of the components of a tuple of integers, at least one. -/
  | collect (lo hi : Int)
  /-- The tuple of the components at these positions. A struct literal may give the fields in any order. -/
  | pick (positions : List Nat)
  /-- `(a, i)` is `a[i]` for an array of structs. -/
  | row
  /-- `(e, n)` is an array of `n` copies of the struct `e`, of type `t`. -/
  | fillRows (t : Ty)
  /-- An array of the components of a tuple of structs, at least one, of type `t`. -/
  | collectRows (t : Ty)
  deriving Repr, DecidableEq, Inhabited

def fit (lo hi n : Int) : Except Fault Val := if inRange lo hi n then .ok (.int n) else .error .overflow

def Prim.eval : Prim → Val → Option (Except Fault Val)
  | .bin op lo hi, .pair (.int a) (.int b) => some <|
    if op.isDiv && b == 0 then .error .divZero
    -- A remainder also faults if the quotient doesn't fit.
    else if op.isDiv && !inRange lo hi (Int.tdiv a b) then .error .overflow
    else fit lo hi (op.eval a b)
  | .cast lo hi, .int n => some (fit lo hi n)
  | .cmp c, .pair (.int a) (.int b) => some (.ok (ofBool (c.eval a b)))
  | .not, .int n => some (.ok (ofBool (n == 0)))
  | .len, .arr xs => some (.ok (.int xs.length))
  | .len, .rows xs => some (.ok (.int xs.length))
  | .row, .pair (.rows xs) (.int i) =>
    some (match rowAt xs i with | some x => .ok x.val | none => .error .bounds)
  | .fillRows _, .pair e (.int n) =>
    some (if inRange 0 maxLen n then .ok (.rows (List.replicate n.toNat e.elem)) else .error .overflow)
  | .idx, .pair (.arr xs) (.int i) => some (if inBounds xs i then .ok (.int (getI xs i)) else .error .bounds)
  | .fill _ _, .pair (.int e) (.int n) =>
    some (if inRange 0 maxLen n then .ok (.arr (List.replicate n.toNat e)) else .error .overflow)
  | .collect _ _, v => v.ints?.map fun xs => .ok (.arr xs)
  | .collectRows _, v => some (.ok (.rows (v.comps.map Val.elem)))
  | .pick is, v => some (.ok (tuple (is.map v.nth)))
  | _, _ => none

/-! ## Variables

The variables of a function are numbered, parameters first.
-/

abbrev Env := List Val

def Env.get (env : Env) (x : Nat) : Val := env.getD x .unit

/-- What an assignment writes to: a variable, a component of one, or several at once. -/
inductive Place where
  | unit
  | var (x : Nat)
  | fst (p : Place)
  | snd (p : Place)
  | pair (p q : Place)
  /-- The part at `way` of the element of the array at `p` whose index is in variable `i`. An integer has no parts. Only a call
  can have it, see `Place.check`. -/
  | elem (p : Place) (i : Nat) (way : List Bool := [])
  deriving Repr, DecidableEq, Inhabited

def Place.read (env : Env) : Place → Val
  | .unit => .unit
  | .var x => env.get x
  | .fst p => (p.read env).fst
  | .snd p => (p.read env).snd
  | .pair p q => .pair (p.read env) (q.read env)
  | .elem p i way =>
    match p.read env with
    | .rows xs => (((rowAt xs (env.get i).toInt).getD .unit).part way).val
    | v => .int (getI v.toArr (env.get i).toInt)

def Place.write (env : Env) : Place → Val → Env
  | .unit, _ => env
  | .var x, v => env.set x v
  | .fst p, v => p.write env (.pair v (p.read env).snd)
  | .snd p, v => p.write env (.pair (p.read env).fst v)
  | .pair p q, v => q.write (p.write env v.fst) v.snd
  | .elem p i way, v =>
    match p.read env with
    | .rows xs =>
      match rowAt xs (env.get i).toInt with
      | some x => p.write env (.rows (xs.set (env.get i).toInt.toNat (v.elem.put way x)))
      | none => env
    | w => p.write env (.arr (setI w.toArr (env.get i).toInt v.toInt))

/-! ### The places of a call

A call that changes several places needs them to be apart. For variables and their components, that depends only on the
program. For two elements of one array, it depends on the indices, unless they are different parts, as in `a[i].x` and `a[j].y`.
-/

/-- The places in a tuple of places. -/
def Place.parts : Place → List Place
  | .unit => []
  | .pair p q => p.parts ++ q.parts
  | p => [p]

/-- The variable where a place is, and the way from there: `false` is `fst` and `true` is `snd`. -/
def Place.path : Place → Option (Nat × List Bool)
  | .var x => some (x, [])
  | .fst p => p.path.map fun (x, way) => (x, way ++ [false])
  | .snd p => p.path.map fun (x, way) => (x, way ++ [true])
  | _ => none

/-- Whether one place is the other or a part of it. Also true if one of them has no path. -/
def Place.meets (p q : Place) : Bool :=
  match p.path, q.path with
  | some (x, s), some (y, t) => x == y && (s.isPrefixOf t || t.isPrefixOf s)
  | _, _ => true

/-- The array of an element, and any other place itself. -/
def Place.whole : Place → Place
  | .elem p _ _ => p
  | p => p

/-- Whether two places of a call overlap, except for two elements of one array. The variable with the index of an element
can't be the other place either. -/
def Place.overlap : Place → Place → Bool
  | .elem p _ _, .elem q _ _ => p != q && p.meets q
  | .elem p i _, q | q, .elem p i _ => p.meets q || (Place.var i).meets q
  | p, q => p.meets q

/-- Whether a call can have these places, as far as that doesn't depend on indices. -/
def apart : List Place → Bool
  | [] => true
  | p :: ps => p.whole.path.isSome && ps.all (!p.overlap ·) && apart ps

/-- The variables whose values have to differ, because they are indices of the same array, and one part would be the other or in it. -/
def clashes : List Place → List (Nat × Nat)
  | [] => []
  | p :: ps => ps.filterMap (fun q => match p, q with
      | .elem p i s, .elem q j t => if p == q && (s.isPrefixOf t || t.isPrefixOf s) then some (i, j) else none
      | _, _ => none) ++ clashes ps

def Place.inside (env : Env) : Place → Bool
  | .elem p i _ =>
    match p.read env with
    | .rows xs => (rowAt xs (env.get i).toInt).isSome
    | v => inBounds v.toArr (env.get i).toInt
  | _ => true

/-- Why a call can't start with the places in `p`, if it can't. `Exp.lower` refuses a program in which this is `stuck`. -/
def Place.check (env : Env) (p : Place) : Option Fault :=
  if !apart p.parts then some .stuck
  else if !p.parts.all (·.inside env) then some .bounds
  else if (clashes p.parts).any fun (i, j) => (env.get i).toInt == (env.get j).toInt then some .assert
  else none

/-! ## Specifications

They are total. An index outside an array gives 0, `a / 0` is 0, and `a % 0` is `a`. The front end refuses a divisor that
isn't a literal above zero.
-/

inductive Spec where
  | unit
  | lit (n : Int)
  /-- The value of a variable now. -/
  | var (x : Nat)
  /-- The value of a parameter on entry. -/
  | old (x : Nat)
  | result
  /-- The variable of a quantifier. The innermost one is 0. -/
  | bound (i : Nat)
  /-- What a `case` or a call of a specification function around this binds. The innermost one is 0. -/
  | arg (i : Nat)
  | pair (a b : Spec)
  | fst (a : Spec)
  | snd (a : Spec)
  | inl (a : Spec)
  | inr (a : Spec)
  /-- `p` if `a` is a left value and `q` if it is a right one. Either sees what is inside as argument 0. -/
  | case (a p q : Spec)
  | bin (op : Op) (a b : Spec)
  | len (a : Spec)
  | idx (a i : Spec)
  /-- Element `i` of an array of structs of type `t`. Outside the array, all its integers are 0. -/
  | row (t : Ty) (a i : Spec)
  | cmp (c : Cmp) (a b : Spec)
  /-- Equality of values of any type. -/
  | same (a b : Spec)
  /-- One array is a rearrangement of the other. -/
  | perm (a b : Spec)
  | not (p : Spec)
  | and (p q : Spec)
  | or (p q : Spec)
  | imp (p q : Spec)
  | ite (c a b : Spec)
  /-- `p` holds for every integer from `lo` up to but not including `hi`. -/
  | all (lo hi p : Spec)
  /-- A specification function with body `f`, which sees only the tuple `a` of its arguments. -/
  | app (f a : Spec)
  deriving Repr, DecidableEq, Inhabited

/-- What a specification can refer to. -/
structure View where
  vars : Env
  old : Env
  result : Val := .unit
  bound : List Int := []
  args : List Val := []

def Val.truth (v : Val) : Bool := v.toInt != 0

def Spec.eval (V : View) : Spec → Val
  | .unit => .unit
  | .lit n => .int n
  | .var x => V.vars.get x
  | .old x => V.old.get x
  | .result => V.result
  | .bound i => .int (V.bound.getD i 0)
  | .arg i => V.args.getD i .unit
  | .pair a b => .pair (a.eval V) (b.eval V)
  | .fst a => (a.eval V).fst
  | .snd a => (a.eval V).snd
  | .inl a => .inl (a.eval V)
  | .inr a => .inr (a.eval V)
  | .case a p q =>
    match a.eval V with
    | .inl v => p.eval { V with args := v :: V.args }
    | .inr v => q.eval { V with args := v :: V.args }
    | _ => .unit
  | .bin op a b => .int (op.eval (a.eval V).toInt (b.eval V).toInt)
  | .len a =>
    match a.eval V with
    | .rows xs => .int xs.length
    | v => .int v.toArr.length
  | .idx a i => .int (getI (a.eval V).toArr (i.eval V).toInt)
  | .row t a i => ((rowAt (a.eval V).toRows (i.eval V).toInt).getD t.zero).val
  | .cmp c a b => ofBool (c.eval (a.eval V).toInt (b.eval V).toInt)
  | .same a b => ofBool (decide (a.eval V = b.eval V))
  | .perm a b =>
    match a.eval V, b.eval V with
    | .rows xs, .rows ys => ofBool (decide (xs.Perm ys))
    | v, w => ofBool (decide (v.toArr.Perm w.toArr))
  | .not p => ofBool (!(p.eval V).truth)
  | .and p q => ofBool ((p.eval V).truth && (q.eval V).truth)
  | .or p q => ofBool ((p.eval V).truth || (q.eval V).truth)
  | .imp p q => ofBool (!(p.eval V).truth || (q.eval V).truth)
  | .ite c a b => if (c.eval V).truth then a.eval V else b.eval V
  | .all lo hi p =>
    ofBool (allInRange (lo.eval V).toInt (hi.eval V).toInt fun k => (p.eval { V with bound := k :: V.bound }).truth)
  | .app f a => f.eval { vars := [], old := [], args := [a.eval V] }

def Spec.holds (p : Spec) (V : View) : Prop := (p.eval V).truth = true

/-! ## Code -/

/-- Expressions and statements. A statement is an expression whose value is `unit`. -/
inductive Exp where
  | unit
  | lit (n : Int)
  | var (x : Nat)
  | pair (a b : Exp)
  | fst (a : Exp)
  | snd (a : Exp)
  /-- A left value of the type `sum _ t`. -/
  | inl (t : Ty) (a : Exp)
  /-- A right value of the type `sum t _`. -/
  | inr (t : Ty) (a : Exp)
  /-- If the value of `e` is a left one, puts what is inside at `p` and goes on with `a`. If it is a right one, puts
  that at `q` and goes on with `b`. `t` is the type of both. -/
  | case (t : Ty) (e : Exp) (p q : Place) (a b : Exp)
  | prim (p : Prim) (a : Exp)
  /-- `b` is evaluated only if `a` is true. -/
  | and (a b : Exp)
  /-- `b` is evaluated only if `a` is false. -/
  | or (a b : Exp)
  /-- `t` is the type of both branches. -/
  | ite (t : Ty) (c a b : Exp)
  /-- Evaluates `a`, drops its value, and then evaluates `b`. -/
  | seq (a b : Exp)
  | assign (p : Place) (a : Exp)
  /-- The value of `a` is `(i, v)`. Then element `i` of the array at `p` becomes `v`. -/
  | store (p : Place) (a : Exp)
  /-- The value of `a` is `(i, v)`. Then the part at `way` of element `i` of the array of structs at `p` becomes `v`. -/
  | storeRow (p : Place) (way : List Bool) (a : Exp)
  /-- The program ignores the invariant and the measure. An audited run (`runWith true`) evaluates the invariant. -/
  | loop (c : Exp) (inv : Spec) (dec : Option Spec) (body : Exp)
  /-- Leaves the function. `t` is the type that this expression has where it stands. -/
  | ret (t : Ty) (a : Exp)
  | assert (c : Exp)
  /-- The program ignores it. An audited run evaluates `p`. -/
  | prove (p : Spec)
  /-- The value of `a` is the tuple of the arguments by value. `p` is the tuple of the places for the `&mut`
  parameters. They are checked and read after `a` is evaluated, and get the final values when the call returns. -/
  | call (f : Nat) (a : Exp) (p : Place)
  /-- `a` is at source position `l`. This only matters for messages. -/
  | at (l : Nat) (a : Exp)
  deriving Repr, Inhabited

structure Fn where
  name : String
  /-- First those by value, then the `&mut` ones. -/
  params : List Ty
  /-- The number of parameters by value. -/
  vals : Nat
  /-- Types of the other variables. -/
  locals : List Ty
  ret : Ty
  /-- Sees the parameters. -/
  req : Spec
  /-- Sees the parameters and the result. The `&mut` parameters have their final values, and the others the ones on
  entry. `old` gives the value on entry of either. -/
  ens : Spec
  /-- Rank and measure. See `Troth.Fn.dec`. -/
  dec : Option (Nat × Spec)
  body : Exp
  deriving Repr, Inhabited

/-- The types of the `&mut` parameters. -/
def Fn.refs (f : Fn) : List Ty := f.params.drop f.vals

/-- Functions are referred to by position. -/
abbrev Prog := List Fn

/-! ## Runs

`timeout` means that the fuel was used up. Only calls and the iterations of loops use fuel.
-/

/-- The outcome of an expression. -/
inductive Out where
  | ok (v : Val) (env : Env)
  | ret (v : Val) (env : Env)
  | fault (f : Fault)
  /-- An audited run came to a contract that is false. -/
  | broken
  | timeout
  deriving Repr, Inhabited

/-- The outcome of a function. -/
inductive End where
  /-- It returned `v`, and `outs` are the final values of its `&mut` parameters. -/
  | done (v : Val) (outs : List Val)
  | fault (f : Fault)
  /-- An audited run came to a contract that is false. -/
  | broken
  | timeout
  deriving Repr, DecidableEq, Inhabited

/-- What the variables of the `&mut` parameters hold. -/
def Fn.finals (f : Fn) (env : Env) : List Val := (List.range' f.vals f.refs.length).map env.get

/-- The outcome of `f` if its body has the outcome `o`. -/
def Out.toEnd (f : Fn) : Out → End
  | .ok v env | .ret v env => .done v (f.finals env)
  | .fault f => .fault f
  | .broken => .broken
  | .timeout => .timeout

def Out.andThen (o : Out) (k : Val → Env → Out) : Out :=
  match o with
  | .ok v env => k v env
  | o => o

/-- Continues with a condition. -/
def Out.test (o : Out) (k : Bool → Env → Out) : Out :=
  o.andThen fun v env =>
    match v.truth? with
    | some b => k b env
    | none => .fault .stuck

/-- At most `n` rounds. The invariant has to hold whenever the loop is about to evaluate its condition. -/
def rounds (inv : Env → Bool) (c body : Env → Out) : Nat → Env → Out
  | 0, _ => .timeout
  | n + 1, env =>
    if inv env then
      (c env).test fun b env => if b then (body env).andThen fun _ env => rounds inv c body n env else .ok .unit env
    else .broken

/-- `call` runs a function on its arguments, `holds` judges `prove` and invariants, and `n` limits the rounds of each
loop. -/
def Exp.run (call : Nat → List Val → End) (holds : Spec → Env → Bool) (n : Nat) : Exp → Env → Out
  | .unit, env => .ok .unit env
  | .lit k, env => .ok (.int k) env
  | .var x, env => .ok (env.get x) env
  | .pair a b, env => (a.run call holds n env).andThen fun v env => (b.run call holds n env).andThen fun w env => .ok (.pair v w) env
  | .fst a, env => (a.run call holds n env).andThen fun v env => .ok v.fst env
  | .snd a, env => (a.run call holds n env).andThen fun v env => .ok v.snd env
  | .inl _ a, env => (a.run call holds n env).andThen fun v env => .ok (.inl v) env
  | .inr _ a, env => (a.run call holds n env).andThen fun v env => .ok (.inr v) env
  | .case _ e p q a b, env => (e.run call holds n env).andThen fun v env =>
    match v with
    | .inl v => a.run call holds n (p.write env v)
    | .inr v => b.run call holds n (q.write env v)
    | _ => .fault .stuck
  | .prim p a, env => (a.run call holds n env).andThen fun v env =>
    match p.eval v with
    | some (.ok w) => .ok w env
    | some (.error f) => .fault f
    | none => .fault .stuck
  | .and a b, env => (a.run call holds n env).test fun x env => if x then (b.run call holds n env).test fun y env => .ok (ofBool y) env
    else .ok (ofBool false) env
  | .or a b, env => (a.run call holds n env).test fun x env => if x then .ok (ofBool true) env
    else (b.run call holds n env).test fun y env => .ok (ofBool y) env
  | .ite _ c a b, env => (c.run call holds n env).test fun x env => if x then a.run call holds n env else b.run call holds n env
  | .seq a b, env => (a.run call holds n env).andThen fun _ env => b.run call holds n env
  | .assign p a, env => (a.run call holds n env).andThen fun v env => .ok .unit (p.write env v)
  | .store p a, env => (a.run call holds n env).andThen fun v env =>
    match v, p.read env with
    | .pair (.int i) (.int e), .arr xs =>
      if inBounds xs i then .ok .unit (p.write env (.arr (setI xs i e))) else .fault .bounds
    | _, _ => .fault .stuck
  | .storeRow p way a, env => (a.run call holds n env).andThen fun v env =>
    match v, p.read env with
    | .pair (.int i) e, .rows xs =>
      match rowAt xs i with
      | some x => .ok .unit (p.write env (.rows (xs.set i.toNat (Elem.put e.elem way x))))
      | none => .fault .bounds
    | _, _ => .fault .stuck
  | .loop c inv _ body, env => rounds (holds inv) (c.run call holds n) (body.run call holds n) n env
  | .ret _ a, env => (a.run call holds n env).andThen fun v env => .ret v env
  | .assert c, env => (c.run call holds n env).test fun x env => if x then .ok .unit env else .fault .assert
  | .prove p, env => if holds p env then .ok .unit env else .broken
  | .call f a p, env => (a.run call holds n env).andThen fun v env =>
    match p.check env with
    | some e => .fault e
    | none =>
      match call f (v.comps ++ (p.read env).comps) with
      | .done w outs => .ok w (p.write env (tuple outs))
      | .fault f => .fault f
      | .broken => .broken
      | .timeout => .timeout
  | .at _ a, env => a.run call holds n env

/-- The variables on entry. -/
def Fn.entry (f : Fn) (args : List Val) : Env := args ++ f.locals.map Ty.default

/-! ## Contracts -/

def argsFit : List Val → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => v.hasTy t && argsFit vs ts
  | _, _ => false

/-- The arguments satisfy `requires`. -/
def Fn.pre (f : Fn) (args : List Val) : Prop := f.req.holds { vars := args, old := args }

/-- The result and the final values satisfy `ensures`. -/
def Fn.post (f : Fn) (args : List Val) (v : Val) (outs : List Val) : Prop :=
  f.ens.holds { vars := args.take f.vals ++ outs, old := args, result := v }

/-! ## Whole programs

An audited run evaluates every contract that it comes to, apart from measures, and ends at the first one that is false.
-/

/-- Whether a call with `args` can go on. An audited run asks for the right types and for what `f` requires. -/
def Fn.admits (audit : Bool) (f : Fn) (args : List Val) : Bool :=
  !audit || argsFit args f.params && (f.req.eval { vars := args, old := args }).truth

/-- The same for a `prove` or an invariant `p` inside of a function that was called with `args`. -/
def judge (audit : Bool) (args : List Val) (p : Spec) (env : Env) : Bool :=
  !audit || (p.eval { vars := env, old := args }).truth

/-- The same for the result and the final values. -/
def Fn.approves (audit : Bool) (f : Fn) (args : List Val) (v : Val) (outs : List Val) : Bool :=
  !audit || v.hasTy f.ret && argsFit outs f.refs &&
    (f.ens.eval { vars := args.take f.vals ++ outs, old := args, result := v }).truth

def End.only (p : Val → List Val → Bool) : End → End
  | .done v outs => if p v outs then .done v outs else .broken
  | o => o

/-- Runs function `f` with fuel `n`. -/
def runWith (audit : Bool) (S : Prog) : Nat → Nat → List Val → End
  | 0, _, _ => .timeout
  | n + 1, f, args =>
    match S[f]? with
    | none => .fault .stuck
    | some fd =>
      if fd.admits audit args then
        ((fd.body.run (runWith audit S n) (judge audit args) n (fd.entry args)).toEnd fd).only (fd.approves audit args)
      else .broken

/-- What a program does. Its contracts have no influence on that. -/
abbrev runFn (S : Prog) : Nat → Nat → List Val → End := runWith false S

end Troth.Src
