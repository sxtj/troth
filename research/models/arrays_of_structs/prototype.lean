import Troth.Lower
import Troth.Semantics

/-!
Runs three small programs with arrays of structs in the source semantics and, lowered, in core, and compares the outcomes. It needs
`prototype.diff`, and so a copy of the repository:

    git apply research/models/arrays_of_structs/prototype.diff
    cd formal && lake build Troth.Lower && lake env lean ../research/models/arrays_of_structs/prototype.lean

It should print `some true` (core's type checker accepts what comes out), the numbers of obligations, 735 cases, 0 of them different, and
277 faults.
-/

open Troth Troth.Src

def i64 : Src.Ty := .int (-9223372036854775808) 9223372036854775807
def u64 : Src.Ty := .int 0 18446744073709551615
def order : Src.Ty := .pair i64 (.pair i64 (.pair i64 .unit))
def v (x : Nat) : Src.Exp := .var x
def field (k : Nat) (e : Src.Exp) : Src.Exp := .fst (k.repeat .snd e)
def row (a i : Src.Exp) : Src.Exp := .prim .row (.pair a i)
def spec (k : Nat) (e : Spec) : Spec := .fst (k.repeat .snd e)
/-- `while i < n && a[i].id != id { i = i + 1; } i` -/
def find : Src.Fn := {
  name := "find", params := [.rows order, u64, i64], vals := 3, locals := [u64], ret := u64
  req := .cmp .le (.var 1) (.len (.var 0)), dec := none
  ens := .imp (.cmp .lt .result (.var 1)) (.cmp .eq (spec 1 (.row order (.var 0) .result)) (.var 2))
  body := .seq (.assign (.var 3) (.lit 0)) (.seq
    (.loop (.and (.prim (.cmp .lt) (.pair (v 3) (v 1))) (.prim .not (.prim (.cmp .eq) (.pair (field 1 (row (v 0) (v 3))) (v 2)))))
      (.cmp .le (.var 3) (.var 1)) none
      (.assign (.var 3) (.prim (.bin .add 0 18446744073709551615) (.pair (v 3) (.lit 1)))))
    (v 3)) }
/-- `a[i] = a[j];` in a loop with one round, and then `a[j].qty = 7; a[i].qty` -/
def move : Src.Fn := {
  name := "move", params := [u64, u64, .rows order], vals := 2, locals := [u64], ret := i64
  req := .lit 1, dec := none
  ens := .same (.row order (.var 2) (.var 0)) (.row order (.old 2) (.var 1))
  body := .seq (.loop (.prim (.cmp .lt) (.pair (v 3) (.lit 1))) (.lit 1) none (.seq
      (.storeRow (.var 2) [] (.pair (v 0) (row (v 2) (v 1))))
      (.assign (.var 3) (.prim (.bin .add 0 18446744073709551615) (.pair (v 3) (.lit 1))))))
    (.seq (.storeRow (.var 2) [true, true, false] (.pair (v 1) (.lit 7))) (field 2 (row (v 2) (v 0)))) }
/-- `[Order { key: 1, id: 2, qty: 3 }; n]` -/
def fresh : Src.Fn := {
  name := "fresh", params := [u64], vals := 1, locals := [], ret := .rows order
  req := .lit 1, ens := .cmp .eq (.len .result) (.var 0), dec := none
  body := .prim (.fillRows order) (.pair (.pair (.lit 1) (.pair (.lit 2) (.pair (.lit 3) .unit))) (v 0)) }
def P : Src.Prog := [find, move, fresh]
def el (a b c : Int) : Elem := .pair (.int a) (.pair (.int b) (.pair (.int c) .unit))

#eval (P.lower).map (·.ok)
#eval (P.lower).map fun Q => Q.map (fun f => (f.obs Q).length)
def ofCore : Troth.Config → String
  | .done vs => s!"done {repr vs}"
  | .fault f => s!"fault {repr f}"
  | _ => "running"
def col (f : Elem → Int) (xs : List Elem) : Troth.Val := .arr (xs.map f)
def k0 : Elem → Int | .pair (.int a) _ => a | _ => 0
def k1 : Elem → Int | .pair _ (.pair (.int a) _) => a | _ => 0
def k2 : Elem → Int | .pair _ (.pair _ (.pair (.int a) _)) => a | _ => 0
def flat : Src.Val → List Troth.Val
  | .int n => [.int n]
  | .rows xs => [col k0 xs, col k1 xs, col k2 xs]
  | .arr xs => [.arr xs]
  | _ => []
def ofSrc : Src.End → String
  | .done v outs => s!"done {repr (flat v ++ outs.flatMap flat)}"
  | .fault f => s!"fault {repr f}"
  | _ => "running"
def core (i : Nat) (args : List Src.Val) : String :=
  match P.lower with
  | none => "none"
  | some Q => match Q[i]? with
    | none => "none"
    | some g => ofCore (Troth.runN Q 2000 (.run g.body .stop (g.entry (args.flatMap flat))))
def arrays : List (List Elem) := (List.range 5).map fun n => (List.range n).map fun (i : Nat) => el (10 * i) (i % 3) (i * i)
def small : List Int := [-1, 0, 1, 2, 3, 4, 5]
def cases : List (Nat × List Src.Val) :=
  arrays.flatMap fun xs => small.flatMap fun a => small.flatMap fun b =>
    [(0, [.rows xs, .int (max a 0), .int b]), (1, [.int (max a 0), .int (max b 0), .rows xs]), (2, [.int (max a 0)])]
#eval cases.length
#eval (cases.filter fun (i, args) => ofSrc (runFn P 50 i args) != core i args).length
#eval (cases.filter fun (i, args) => (ofSrc (runFn P 50 i args)).startsWith "fault").length
