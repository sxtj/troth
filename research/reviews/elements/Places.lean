import Troth
/-!
Two questions about the definitions in `Source.lean` that no theorem answers, asked by running them.

    cd formal && python3 ../tools/limit.py --seconds 60 4 lake env lean ../research/reviews/elements/Places.lean

1. Does an audited run notice a false contract if the value is in an element of an array?
2. Is `Place.check` exact? Every one, two and three of the places below are written with new values. If the check allows it,
   reading has to give these values, in every order of the places. If it says `stuck` or `assert`, some order has to lose one.
-/

open Troth Troth.Src

namespace Audits

private def byte : Src.Ty := .int 0 255
private def fn (params : List Src.Ty) (vals : Nat) (ens : Spec) (body : Exp) : Src.Fn :=
  { name := "f", params, vals, locals := [byte], ret := byte, req := .lit 1, ens, dec := none, body }
/-- `f(&mut a)` calls `g(&mut a[1])`, which does `x = k` and ensures `final(x) <= 8`. The index is variable 1. -/
private def S (k : Int) (ens : Spec) : Src.Prog :=
  [fn [.arr 0 255] 0 ens (.seq (.assign (.var 1) (.lit 1)) (.call 1 .unit (.pair (.elem (.var 0) 1) .unit))),
   fn [byte] 0 (.cmp .le (.var 0) (.lit 8)) (.seq (.assign (.var 0) (.lit k)) (.lit 0))]
private def end_ (audit : Bool) (k : Int) (ens : Spec) : End := runWith audit (S k ens) 9 0 [.arr [5, 6, 7]]
/-- `final(a)[1] == n`. -/
private def is (n : Int) : Spec := .cmp .eq (.idx (.var 0) (.lit 1)) (.lit n)

example : end_ true 8 (is 8) = .done (.int 0) [.arr [5, 8, 7]] ∧ end_ true 8 (is 6) = .broken ∧ end_ true 9 (.lit 1) = .broken ∧
    end_ true (-300) (.lit 1) = .broken ∧ end_ false 9 (is 6) = .done (.int 0) [.arr [5, 9, 7]] := by decide +kernel

end Audits

/-- Variables 0, 3, 5 and 6 are indices. Variables 3 and 6 have the same value, and 5 is outside of every array. -/
def env : Env := [.int 0, .arr [1, 2, 3],
  .pair (.int 5) (.arr [4, 6]), .int 1, .pair (.pair (.int 1) (.int 2)) (.arr [8, 9]), .int 9, .int 1]

def places : List Place :=
  let arrays := [.var 1, .snd (.var 2), .snd (.var 4)]
  [.var 0, .var 3, .var 2, .var 4, .fst (.var 2), .fst (.var 4), .fst (.fst (.var 4)), .snd (.fst (.var 4))] ++ arrays ++
    arrays.flatMap fun a => [0, 3, 5, 6].map (.elem a)

/-- Another value of the same shape, and arrays get longer. -/
def other (k : Int) : Src.Val → Src.Val
  | .int n => .int (n + k)
  | .arr ns => .arr ((ns.map (· + k)) ++ [k])
  | .pair a b => .pair (other k a) (other (k + 10) b)
  | v => v

def together (ps : List Place) : Place := ps.foldr .pair .unit

/-- Whether every place has its own new value after all of them are written in this order. -/
def kept (ps : List (Place × Int)) : Bool :=
  let values := ps.map fun (p, k) => other k (p.read env)
  let after := (together (ps.map (·.1))).write env (tuple values)
  -- The elements that the call was about are the ones with the indices from before it.
  ps.all fun (p, k) => match p with
    | .elem a i => getI (a.read after).toArr (env.get i).toInt == (other k (p.read env)).toInt && (after.get i) == env.get i
    | p => p.read after == other k (p.read env)

def orders : List (Place × Int) → List (List (Place × Int))
  | [] => [[]]
  | [x] => [[x]]
  | [x, y] => [[x, y], [y, x]]
  | [x, y, z] => [[x, y, z], [x, z, y], [y, x, z], [y, z, x], [z, x, y], [z, y, x]]
  | _ => []

def report : IO Unit := do
  let lists := places.map ([·]) ++ places.flatMap (fun p => places.map fun q => [p, q]) ++
    places.flatMap fun p => places.flatMap fun q => places.map fun r => [p, q, r]
  let mut counts : List (String × Nat) := []
  let mut wrong := 0
  for ps in lists do
    let all := (orders (ps.zip [1000, 2000, 3000])).all kept
    let found := (together ps).check env
    let name := match found with | none => "none" | some .stuck => "stuck" | some .assert => "assert" | some .bounds => "bounds" | _ => "?"
    let ok := match found with
      | none => all
      | some .stuck | some .assert => !all
      | some .bounds => ps.any fun p => !p.inside env
      | _ => false
    if !ok then
      wrong := wrong + 1
      if wrong < 5 then IO.println s!"{repr ps}: {name}, but kept = {all}"
    counts := if counts.any (·.1 == name) then counts.map fun (n, c) => if n == name then (n, c + 1) else (n, c) else (name, 1) :: counts
  IO.println s!"{lists.length} lists of places, {counts}, {wrong} wrong"

#eval report
