import Troth
/-!
What the headline theorems say, written out a second time. `audit.sh` compiles this file, so it fails if a
theorem in `Troth/` starts to say something else. What the words mean is still defined elsewhere, in `Troth/`:
- Source programs (`Src.runFn`, `Src.Fn.pre`, ...) in `Source.lean`, with arithmetic and arrays from `Semantics.lean`.
- Core programs in `Syntax.lean`, their runs and formulas (`runN`, `Form.holds`, ...) in `Semantics.lean`, and their types
  (`Prog.ok`, `valsFit`, `Fn.start`, ...) in `Typing.lean`.
- `Fn.post`, `Fn.verified` and `Config.broken` in `Hoare.lean`, `holdAll` and `allValid` in `VCGen.lean`, `Fn.obs` in
  `SymExec.lean`, and `erase` in `Erasure.lean`.
- A step function in a loop (`Src.serve`, `Src.Allowed`, `Src.Ran`, `Src.Fn.stepShape`) in `Serve.lean`, and the two functions that `troth build`
  adds (`Src.startStep`, `Src.stepStep`, `Src.Spec.within`) in `Link.lean`.
- How source and core values correspond (`Src.Prog.lower`, `leaves`, `Src.tupleTy`, `Src.cols` for arrays of structs) in `Lower.lean`, `LowerExp.lean`
  and `Columns.lean`.
- The checker: `Cert.check` and `Prog.check` in `Check.lean`, and `Src.Prog.check` in `LowerSound.lean`.
-/

open Troth

/-! ## Source programs -/

example : ∀ {S : Src.Prog} {n m : Nat}, n ≤ m → ∀ (i : Nat) (args : List Src.Val),
    Src.runFn S n i args = .timeout ∨ Src.runFn S m i args = Src.runFn S n i args :=
  @Troth.Src.runFn_mono

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → f.pre args → ∀ n : Nat,
    match Src.runFn S n i args with
    | .done v outs => v.hasTy f.ret = true ∧ Src.argsFit outs f.refs = true ∧ f.post args v outs
    | .fault _ => False
    | .broken => False
    | .timeout => True :=
  @Troth.Src.source_sound

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → f.pre args → ∀ n : Nat,
    Src.runWith true S n i args ≠ .broken ∧ Src.runWith true S n i args = Src.runFn S n i args :=
  @Troth.Src.source_claims

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.dec.isSome = true → ∀ {args : List Src.Val}, Src.argsFit args f.params = true → f.pre args →
    ∃ n v outs, Src.runFn S n i args = .done v outs ∧ v.hasTy f.ret = true ∧ Src.argsFit outs f.refs = true ∧
      f.post args v outs :=
  @Troth.Src.source_total

example : ∀ {S : Src.Prog} {P : Prog}, S.lower = some P → P.ok = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → ∀ n : Nat,
    ∃ g, P[i]? = some g ∧
      match Src.runFn S (n + 1) i args with
      | .done v outs => v.hasTy f.ret = true ∧ Src.argsFit outs f.refs = true ∧
          ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .done (v.leaves f.ret ++ (Src.tuple outs).leaves (Src.tupleTy f.refs))
      | .fault e => e ≠ .stuck ∧ ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .fault e
      | .broken => False
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .run s k σ :=
  @Troth.Src.source_run

/-! ## A step function in a loop -/

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.stepShape = true → ∀ (n : Nat) (s : Src.Val) (xs : List Src.Val),
    Src.Allowed f s xs (Src.serve S i f n s xs).1 ∧
      match (Src.serve S i f n s xs).2 with
      | .finished => (Src.serve S i f n s xs).1.length = xs.length
      | .refused => True
      | .timeout => True
      | .failed _ => False :=
  @Troth.Src.serve_sound

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.dec.isSome = true → ∀ (s : Src.Val) (xs : List Src.Val),
    ∃ n, ∀ m, n ≤ m → (Src.serve S i f m s xs).2 ≠ .timeout :=
  @Troth.Src.serve_total

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.stepShape = true → ∀ (n : Nat) (s : Src.Val) (xs : List Src.Val),
    ∃ made rest u, xs = made ++ rest ∧ Src.Ran S i f n s made (Src.serve S i f n s xs).1 u ∧
      match (Src.serve S i f n s xs).2 with
      | .finished => rest = []
      | .refused => ∃ x r, rest = x :: r ∧ ¬ (Src.argsFit [u, x] f.params = true ∧ f.pre [u, x])
      | .timeout => ∃ x r, rest = x :: r ∧ Src.runFn S n i [u, x] = .timeout
      | .failed _ => False :=
  @Troth.Src.serve_exact

/-- `j` is `step`, `i` is `start`, and `k` and `l` are the two functions that `troth build` adds. -/
example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i j k l : Nat} {g f : Src.Fn} {t : Src.Ty},
    S[j]? = some f → S[k]? = some (Src.startStep i j f) → S[l]? = some (Src.stepStep j f t) → S[i]? = some g →
    f.params = [t, .arr 0 255] → f.req.within 2 = true → ∀ {n : Nat} {s : Src.Val}, Src.runFn S n i [] = .done s [] →
    ∀ (m : Nat) (xs : List Src.Val), (∀ x ∈ xs, x.hasTy (.arr 0 255) = true) → (Src.serve S j f m s xs).2 ≠ .refused :=
  @Troth.Src.linked_enough

/-! ## Core programs -/

example : ∀ {P : Prog} {cs : List Cert}, P.check cs = true → ∀ {f : Fn}, f ∈ P →
    ∀ {vs : List Val}, valsFit vs (tys f.params) = true → f.req.holds (f.entry vs) → ∀ n : Nat,
    ¬ (runN P n (f.start vs)).broken P :=
  @Troth.verified_claims

example : ∀ {P : Prog} {cs : List Cert}, P.check cs = true → ∀ {f : Fn}, f ∈ P →
    ∀ {vs : List Val}, valsFit vs (tys f.params) = true → f.req.holds (f.entry vs) → ∀ n : Nat,
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs
    | .fault _ => False :=
  @Troth.verified_sound

example : ∀ {P : Prog} {cs : List Cert}, P.check cs = true → ∀ {f : Fn}, f ∈ P → f.dec.isSome = true →
    ∀ {vs : List Val}, valsFit vs (tys f.params) = true → f.req.holds (f.entry vs) →
    ∃ n rs, runN P n (f.start vs) = .done rs ∧ valsFit rs (tys f.rets) = true ∧ f.post vs rs :=
  @Troth.verified_total

example : ∀ {P : Prog}, P.ok = true → ∀ {f : Fn}, f ∈ P →
    ∀ {vs : List Val}, valsFit vs (tys f.params) = true → ∀ n : Nat,
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true
    | .fault e => e ≠ .stuck :=
  @Troth.type_safety

example : ∀ (P : Prog) (n : Nat) (c : Config), runN P.erase n c.erase = (runN P n c).erase :=
  @Troth.erasure

example : ∀ (c : Cert) {Γ : List Form}, c.check Γ = true → ∀ α, ¬ holdAll α Γ :=
  @Troth.Cert.check_sound

example : ∀ {P : Prog}, P.ok = true → ∀ {f : Fn}, f ∈ P → allValid (f.obs P) → f.verified P :=
  @Troth.Fn.obs_sound

example : ∀ {P : Prog}, P.ok = true → (∀ f ∈ P, f.verified P) → ∀ {f : Fn}, f ∈ P →
    ∀ {vs : List Val}, valsFit vs (tys f.params) = true → f.req.holds (f.entry vs) → ∀ n : Nat,
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs
    | .fault _ => False :=
  @Troth.wp_safe

/-! ## What an audit finds

`source_claims` would say nothing if an audited run were never `broken`. Each of these functions comes to a contract that
is false, while the program itself returns or, in one example, never ends. -/

namespace Examples
open Troth.Src

private def byte : Src.Ty := .int 0 255
private def fn (locals : List Src.Ty) (req : Spec) (body : Exp) : Src.Fn :=
  { name := "f", params := [byte], vals := 1, locals, ret := byte, req, ens := .lit 1, dec := none, body }
private def add (x : Nat) : Exp := .assign (.var x) (.prim (.bin .add 0 255) (.pair (.var x) (.lit 1)))
private def audit (S : Src.Prog) : End := runWith true S 9 0 [.int 7]

/-- `prove x == 8`, where `x` is 7. -/
example : let S := [fn [] (.lit 1) (.seq (.prove (.cmp .eq (.var 0) (.lit 8))) (.var 0))]
    audit S = .broken ∧ runFn S 9 0 [.int 7] = .done (.int 7) [] := by decide +kernel

/-- `prove x == old(x)` after `x = x + 1`. With `old(x) + 1`, it is true. -/
example : let S (p : Spec) := [fn [] (.lit 1) (.seq (add 0) (.seq (.prove (.cmp .eq (.var 0) p)) (.var 0)))]
    audit (S (.old 0)) = .broken ∧ audit (S (.bin .add (.old 0) (.lit 1))) = .done (.int 8) [] := by decide +kernel

/-- `while y < 3 invariant y <= k { y = y + 1; }`. For `k = 2` it is false when the condition is evaluated for the last
time, and for `k = 0` in the second round. -/
example : let S (k : Int) := [fn [byte] (.lit 1) (.seq
      (.loop (.prim (.cmp .lt) (.pair (.var 1) (.lit 3))) (.cmp .le (.var 1) (.lit k)) none (add 1)) (.var 1))]
    audit (S 0) = .broken ∧ audit (S 2) = .broken ∧ audit (S 3) = .done (.int 3) [] := by decide +kernel

/-- `while true invariant y == 0 { y = 1; }`. The program never ends, and the audit ends in the second round. -/
example : let S := [fn [byte] (.lit 1) (.seq (.loop (.lit 1) (.cmp .eq (.var 1) (.lit 0)) none (.assign (.var 1) (.lit 1)))
      (.var 0))]
    audit S = .broken ∧ runFn S 9 0 [.int 7] = .timeout := by decide +kernel

/-- A call with `k` of a function that requires `x <= 9` and ensures `result <= 8`. The type of `x` excludes -300. -/
example : let S (k : Int) := [fn [] (.lit 1) (.call 1 (.pair (.lit k) .unit) .unit),
      { fn [] (.cmp .le (.var 0) (.lit 9)) (.var 0) with ens := .cmp .le .result (.lit 8) }]
    audit (S 8) = .done (.int 8) [] ∧ audit (S 9) = .broken ∧ audit (S 10) = .broken ∧ audit (S (-300)) = .broken ∧
      runFn (S 10) 9 0 [.int 7] = .done (.int 10) [] := by decide +kernel

/-- `g(&mut x); e`, where `g` does `x = k` and ensures `final(x) <= 8`. The type of `x` excludes -300, also if nobody reads
`x` after the call. -/
example : let S (k : Int) (e : Exp) := [fn [] (.lit 1) (.seq (.call 1 .unit (.pair (.var 0) .unit)) e),
      { fn [] (.lit 1) (.seq (.assign (.var 0) (.lit k)) (.lit 0)) with vals := 0, ens := .cmp .le (.var 0) (.lit 8) }]
    audit (S 8 (.var 0)) = .done (.int 8) [] ∧ audit (S 9 (.var 0)) = .broken ∧
      runFn (S 9 (.var 0)) 9 0 [.int 7] = .done (.int 9) [] ∧ audit (S (-300) (.lit 0)) = .broken ∧
      runFn (S (-300) (.lit 0)) 9 0 [.int 7] = .done (.int 0) [] := by decide +kernel

/-! ## Elements of arrays as `&mut` arguments

`swap(&mut p, &mut q); 0`, where variable 0 is an array and the parameters are `i` and `j`. The second value is the array
after the call. -/

private def bytes : Src.Ty := .arr 0 255
private def swap (p q : Place) : Src.Prog :=
  [{ fn [] (.lit 1) (.seq (.call 1 .unit (.pair p (.pair q .unit))) (.lit 0)) with params := [byte, byte, bytes], vals := 2 },
    { fn [byte] (.lit 1) (.seq (.assign (.var 2) (.var 0)) (.seq (.assign (.var 0) (.var 1)) (.seq (.assign (.var 1) (.var 2)) (.lit 0))))
      with params := [byte, byte], vals := 0 }]
private def swapped (p q : Place) (i j : Int) : End := runFn (swap p q) 9 0 [.int i, .int j, .arr [5, 6, 7]]

/-- `a[i]` and `a[j]`: different elements, the same one, and one that doesn't exist, which counts first. -/
example : let run := swapped (.elem (.var 2) 0) (.elem (.var 2) 1)
    run 0 2 = .done (.int 0) [.arr [7, 6, 5]] ∧ run 1 1 = .fault .assert ∧ run 0 3 = .fault .bounds ∧ run 3 3 = .fault .bounds ∧
      run (-1) 0 = .fault .bounds ∧ ((swap (.elem (.var 2) 0) (.elem (.var 2) 1)).lower).isSome = true := by decide +kernel

/-- An array and its own element, and an index that the same call changes. No program that `trothck` accepts has these. -/
example : let bad p q := swapped p q 0 1 = .fault .stuck ∧ (swap p q).lower.isNone = true
    bad (.elem (.var 2) 0) (.var 2) ∧ bad (.var 0) (.elem (.var 2) 0) ∧ bad (.elem (.var 2) 0) (.var 0) ∧
      bad (.var 0) (.var 0) ∧ bad (.elem (.elem (.var 2) 0) 0) (.var 1) := by decide +kernel

/-- Which places are apart: a whole and its part in either order, also with another place between them, and what has nothing in
common. Elements of one array count as apart here, because that is up to their indices. -/
example : let s : Place := .var 0
    apart [s, s.fst] = false ∧ apart [s.fst, s] = false ∧ apart [s, .var 1, s.snd] = false ∧ apart [s.fst, .var 1, s.fst] = false ∧
      apart [.elem s.fst 1, s] = false ∧ apart [s, .elem s.fst 1] = false ∧ apart [.elem s.fst 1, .var 2, .var 1] = false ∧
      apart [s.fst, s.snd, .var 1] = true ∧ apart [.elem s.fst 1, .elem s.fst 2, .elem s.snd 1, .var 3] = true := by decide +kernel

/-- The same for an array of structs with two fields, for elements of type `t`, or for parts of that type. -/
private def swapIn (t : Src.Ty) (p q : Place) : Src.Prog :=
  let array := .rows (.pair byte (.pair byte .unit))
  (swap p q).zipWith (fun f (params, locals) => { f with params, locals }) [([byte, byte, array], []), ([t, t], [t])]
private def two (a b c d : Int) : Src.Val := .rows [.pair (.int a) (.pair (.int b) .unit), .pair (.int c) (.pair (.int d) .unit)]

/-- Two elements, two different fields, which can be of the same element, and the same field of two elements. An element and its own
field in either order have to be of different elements, and a part has to have an integer. -/
example : let pair : Src.Ty := .pair byte (.pair byte .unit)
    let run t (v w : List Bool) i j := runFn (swapIn t (.elem (.var 2) 0 v) (.elem (.var 2) 1 w)) 9 0 [.int i, .int j, two 1 2 3 4]
    let accepted t (v w : List Bool) := (swapIn t (.elem (.var 2) 0 v) (.elem (.var 2) 1 w)).lower.isSome
    let x := [false]; let y := [true, false]
    run pair [] [] 0 1 = .done (.int 0) [two 3 4 1 2] ∧ run pair [] [] 1 1 = .fault .assert ∧
      run byte x y 1 1 = .done (.int 0) [two 1 2 4 3] ∧ run byte x y 0 1 = .done (.int 0) [two 4 2 3 1] ∧
      run byte y y 0 1 = .done (.int 0) [two 1 4 3 2] ∧ run byte y y 0 0 = .fault .assert ∧ run byte x y 1 2 = .fault .bounds ∧
      run byte [] x 1 1 = .fault .assert ∧ run byte y [] 1 1 = .fault .assert ∧
      accepted pair [] [] = true ∧ accepted byte x y = true ∧ accepted byte [] x = false ∧ accepted .unit [true, true] [true, true] = false := by
  decide +kernel

/-! ## Permutations of tables -/

private def columns : Var → Troth.Val
  | 0 | 1 => .arr [1, 2]
  | 2 => .arr [2, 1]
  | 3 => .arr [5]
  | 4 => .arr [1, 1]
  | 5 => .arr [1, 0]
  | _ => .int 0

/-- (1, 1), (2, 2) are a rearrangement of (2, 2), (1, 1), and not of (1, 2), (2, 1), although each column is one. -/
example : let perm (as bs : List Nat) := (Form.perm (as.map .var) (bs.map .var)).eval columns []
    perm [0] [2] = true ∧ perm [0, 1] [2, 2] = true ∧ perm [0, 1] [0, 2] = false ∧ perm [0, 1] [0] = false := by decide +kernel

/-- A swap of the rows of (1, 5), (2, 0), whose second column has only one element, is none. The lemma doesn't say so either. -/
example : (match (Lemma.permSwap [.var 0, .var 3] (.lit 0) (.lit 1)).form with
    | some (.imp c p) => (c.eval columns [], p.eval columns [])
    | _ => (true, true)) = (false, false) := by decide +kernel

/-- What the lemma about positions asks for, and whether the one table is a permutation of the other. -/
private def positions (as bs : List Nat) (p : List Int) : Option (Bool × Bool) :=
  match (Lemma.permIndex (as.map .var) (bs.map .var) (.var 9)).form with
  | some (.imp c q) => let α := put columns 9 (.arr p); some (c.eval α [], q.eval α [])
  | _ => none

/-- Row by row, whatever the length of the second column, and for tables without rows. -/
example : positions [0, 1] [2, 2] [1, 0] = some (true, true) ∧ positions [3, 0] [3, 1] [0] = some (true, true) ∧
    positions [6] [7] [] = some (true, true) := by decide +kernel

/-- 1, 1 isn't a permutation of 1, 2, although each element is there. Neither is 1, 0, although there is a 0 where the array ends. Nor are
tables of different length, or with other rows. Without as many columns in both, there is no lemma. -/
example : positions [4] [0] [0, 0] = some (false, false) ∧ positions [5] [0] [0, 7] = some (false, false) ∧
    positions [5] [0] [0, -1] = some (false, false) ∧ positions [3] [0] [0] = some (false, false) ∧
    positions [0, 1] [0, 2] [0, 1] = some (false, false) ∧ positions [0, 1] [2] [1, 0] = none := by decide +kernel

/-! ## Loops

`step(s, x)` returns `(s + x, s + x)`, so the outputs are the sums so far. -/

private def sums (req : Spec) : Src.Fn :=
  let sum := .prim (.bin .add 0 255) (.pair (.var 0) (.var 1))
  { fn [] req (.pair sum (.pair sum .unit)) with params := [byte, byte], vals := 2, ret := .pair byte (.pair byte .unit) }
private def loop (f : Src.Fn) (n : Nat) (xs : List Int) : List Src.Val × Stop := serve [f] 0 f n (.int 1) (xs.map .int)

/-- With `requires s + x <= 200`, the loop stops before a call where that is false, or where the input doesn't have its type.
Without it, the call faults, and `trothck` doesn't accept the function. -/
example : let f := sums (.cmp .le (.bin .add (.var 0) (.var 1)) (.lit 200))
    loop f 9 [2, 3] = ([.int 3, .int 6], .finished) ∧ loop f 9 [2, 198, 3] = ([.int 3], .refused) ∧
      loop f 9 [2, -1, 3] = ([.int 3], .refused) ∧ loop f 0 [2] = ([], .timeout) ∧
      loop (sums (.lit 1)) 9 [2, 253, 3] = ([.int 3], .failed (.fault .overflow)) := by decide +kernel

/-- The same, and the contract says it: the new state and the output are both `s + x`. -/
private def summed : Src.Fn :=
  let sum : Spec := .bin .add (.var 0) (.var 1)
  { sums (.lit 1) with ens := .and (.cmp .eq (.fst .result) sum) (.cmp .eq (.fst (.snd .result)) sum) }

private theorem summed_iff {s x : Int} {y : Src.Val} {xs ys : List Src.Val} :
    Allowed summed (.int s) (.int x :: xs) (y :: ys) ↔
      inRange 0 255 s = true ∧ inRange 0 255 x = true ∧ inRange 0 255 (s + x) = true ∧ y = .int (s + x) ∧ Allowed summed (.int (s + x)) xs ys := by
  constructor
  · rintro ⟨⟩
    rename_i t h1 h2 h3 h4 h5
    cases t <;> cases y <;>
      simp_all [summed, sums, fn, byte, Src.Val.hasTy, Src.argsFit, Src.Fn.pre, Src.Fn.post, Spec.holds, Spec.eval, Src.Val.truth, Src.Val.toInt, Src.Val.fst, Src.Val.snd,
        Op.eval, Cmp.eval, ofBool, Env.get]
  · rintro ⟨h1, h2, h3, rfl, h⟩
    refine .step (t := .int (s + x)) ?_ ?_ ?_ ?_ h <;>
      simp_all [summed, sums, fn, byte, Src.Val.hasTy, Src.argsFit, Src.Fn.pre, Src.Fn.post, Spec.holds, Spec.eval, Src.Val.truth, Src.Val.toInt, Src.Val.fst, Src.Val.snd,
        Op.eval, Cmp.eval, ofBool, Env.get]

/-- What `Allowed` allows. Each state goes into the next call: from 1, the inputs 2 and 3 give 3 and 6. Another output isn't
allowed, in the first call or later, and neither is one for which there is no input. There may be fewer outputs than inputs. -/
example : let ok := fun (xs ys : List Int) => Allowed summed (.int 1) (xs.map .int) (ys.map .int)
    ok [2, 3] [3, 6] ∧ ok [2, 3] [3] ∧ ¬ ok [2, 3] [4] ∧ ¬ ok [2, 3] [3, 4] ∧ ¬ ok [2] [3, 6] := by
  simp only [List.map, summed_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide, by decide, rfl, by decide, by decide, by decide, rfl, .nil⟩
  · exact ⟨by decide, by decide, by decide, rfl, .nil⟩
  · rintro ⟨_, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, _, _, _, h, _⟩; cases h
  · rintro ⟨_, _, _, _, h⟩; cases h

/-- Which functions can be a step. Not one with an `&mut` parameter, with one or three parameters, with a result that isn't
a tuple of two, or with another type for the new state. The last two are what a loop does with a result that isn't a state and an output. -/
example : let f := sums (.lit 1)
    f.stepShape = true ∧ { f with vals := 1 }.stepShape = false ∧ { f with params := [byte] }.stepShape = false ∧
      { f with params := [byte, byte, byte], vals := 3 }.stepShape = false ∧ { f with ret := byte }.stepShape = false ∧
      { f with ret := .pair byte byte }.stepShape = false ∧
      { f with ret := .pair byte (.pair byte (.pair byte .unit)) }.stepShape = false ∧
      { f with ret := .pair (.int 0 9) (.pair byte .unit) }.stepShape = false ∧
      loop { f with ret := byte, body := .var 0 } 9 [2, 3] = ([], .failed (.done (.int 1) [])) ∧
      loop { f with vals := 1, body := .pair (.var 0) (.pair (.var 1) .unit) } 9 [2, 3] =
        ([], .failed (.done (.pair (.int 1) (.pair (.int 2) .unit)) [.int 2])) := by decide +kernel

end Examples
