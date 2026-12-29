import Troth
/-!
Attacks on `Src.source_claims`, from research/reviews/FOUNDATIONS_AUDIT.md, section 5. For commit `285153f`. Not part of the
build. To run it there:

    cd formal && lake env lean ../research/reviews/foundations/Attack.lean
-/
open Troth
namespace Troth.Src.Attack

/-! Wrong lowerings, made by changing the source program before the real one. -/

structure Pre where
  dec : Option Spec → Option Spec := id
  prove : Spec → Spec := id
  inv : Bool → Spec → Spec := fun _ => id     -- true: the body has a loop
  arm : Spec → Spec := id                      -- `prove` inside of a match arm
  late : Spec → Spec := id                     -- `prove` after an `if` with a return
  req : Spec → Spec := id
  ens : Spec → Spec := id
  fdec : Option (Nat × Spec) → Option (Nat × Spec) := id

def hasLoop (s : String) (e : Exp) : Bool := ((toString (repr e)).splitOn s).length > 1

partial def Pre.exp (q : Pre) (late arm : Bool) : Exp → Exp
  | .prove p => .prove (if arm then q.arm (q.prove p) else if late then q.late (q.prove p) else q.prove p)
  | .loop c i d b => .loop c (q.inv (hasLoop "loop" b) i) (q.dec d) (q.exp late arm b)
  | .seq a b => .seq (q.exp late arm a) (q.exp (late || hasLoop "ret" a) arm b)
  | .case t e x y a b => .case t e x y (q.exp late true a) (q.exp late true b)
  | .ite t c a b => .ite t c (q.exp late arm a) (q.exp late arm b)
  | .at l a => .at l (q.exp late arm a)
  | e => e

def Pre.prog (q : Pre) (S : Prog) : Prog := S.map fun f =>
  { f with req := q.req f.req, ens := q.ens f.ens, dec := q.fdec f.dec, body := q.exp false false f.body }

def lits (n : Nat) : List Cert :=
  let r := List.range n
  r.map (fun i => .lin [(i, 1)]) ++ r.flatMap (fun i => r.flatMap fun j => [.contra i j, .lin [(i, 1), (j, 1)], .lin [(i, 1), (j, -1)]])

/-- A small search. What it finds is checked by `check`. -/
partial def find : Nat → List Form → Option Cert
  | 0, _ => none
  | d + 1, Γ =>
    match (lits Γ.length).find? (·.check Γ) with
    | some c => some c
    | none => (List.range Γ.length).reverse.findSome? fun i =>
      match Γ[i]?.bind Form.disj with
      | some (p, q) => do some (.cases i (← find d (Γ ++ [p])) (← find d (Γ ++ [q])))
      | none => match Γ[i]? with
        | some p => if p.parts.isEmpty then none else (find d (Γ ++ p.parts)).map (.expand i)
        | none => none

def accepts (S : Prog) : Bool :=
  match S.lower with
  | none => false
  | some P => match P.obs.mapM fun o => find 3 (o.hyps ++ [.not o.goal]) with
    | some cs => S.check cs
    | none => false

def byte : Src.Ty := .int 0 255
def fn (locals : List Src.Ty) (body : Exp) (req : Spec := .lit 1) (ens : Spec := .lit 1) (dec : Option (Nat × Spec) := none) : Fn :=
  { name := "f", params := [byte], locals, ret := byte, req, ens, dec, body }
def is (x : Nat) (k : Int) : Spec := .cmp .eq (.var x) (.lit k)
def set (x : Nat) (k : Int) : Exp := .assign (.var x) (.lit k)
def lt1 (x : Nat) : Exp := .prim (.cmp .lt) (.pair (.var x) (.lit 1))
def eqk (x : Nat) (k : Int) : Exp := .prim (.cmp .eq) (.pair (.var x) (.lit k))
def body (es : List Exp) : Exp := es.foldr .seq (.var 0)
def yes (_ : Spec) : Spec := .lit 1

/-- old(x) reads the current value -/
def noOld : Spec → Spec
  | .old x => .var x | .cmp c a b => .cmp c (noOld a) (noOld b) | s => s

def nested (outer inner : Spec) : Prog := [fn [byte, byte] (body [.loop (lt1 1) outer none (.seq (set 2 0) (.seq (.loop (lt1 2) inner none (set 2 1)) (set 1 1)))])]
def cases : List (String × Pre × Prog × Prog) := [
  -- name, wrong lowering, a program with a false contract, the same with a true one
  ("old is the current value", { prove := noOld }, [fn [] (body [set 0 8, .prove (.cmp .eq (.var 0) (.old 0))])],
     [fn [] (body [set 0 8, .prove (is 0 8)])]),
  ("outer invariants dropped", { inv := fun b p => if b then .lit 1 else p }, nested (is 1 0) (.lit 1), nested (.lit 1) (.lit 1)),
  ("inner invariants dropped", { inv := fun b p => if b then p else .lit 1 }, nested (.lit 1) (is 2 0), nested (.lit 1) (.lit 1)),
  ("requires of callees dropped", { req := yes }, [fn [] (.call 1 (.pair (.var 0) .unit)), fn [] (.var 0) (is 0 8)],
     [fn [] (.call 1 (.pair (.lit 8) .unit)), fn [] (.var 0) (is 0 8)]),
  ("prove in a match arm dropped", { arm := yes },
     [fn [byte, byte] (body [.case .unit (.inl byte (.var 0)) (.var 1) (.var 2) (.prove (.lit 0)) .unit])],
     [fn [byte, byte] (body [.case .unit (.inl byte (.var 0)) (.var 1) (.var 2) (.prove (.lit 1)) .unit])]),
  ("prove after a possible return dropped", { late := yes },
     [fn [] (body [.ite .unit (eqk 0 3) (.ret .unit (.var 0)) .unit, .prove (.lit 0)])],
     [fn [] (body [.ite .unit (eqk 0 3) (.ret .unit (.var 0)) .unit, .prove (.lit 1)])]),
  ("ensures dropped", { ens := yes }, [fn [] (.var 0) (.lit 1) (.lit 0)], [fn [] (.var 0)]),
  ("measures of loops dropped", { dec := fun _ => none }, [fn [byte] (body [.loop (lt1 1) (.lit 1) (some (.lit 5)) (set 1 1)])],
     [fn [byte] (body [.loop (lt1 1) (.lit 1) none (set 1 1)])]),
  ("measures replaced by ones that work", { dec := fun _ => some (.bin .sub (.lit 1) (.var 1)) },
     [fn [byte] (body [.loop (lt1 1) (.lit 1) (some (.lit 5)) (set 1 1)]) (dec := some (0, .lit 0))],
     [fn [byte] (body [.loop (lt1 1) (.lit 1) (some (.bin .sub (.lit 1) (.var 1))) (set 1 1)]) (dec := some (0, .lit 0))]),
  ("prove after a return dropped", { late := yes }, [fn [] (.seq (.ret .unit (.var 0)) (body [.prove (.lit 0)]))], [fn [] (.var 0)]) ]

#eval do
  IO.println "wrong lowering | real one accepts true/false contract | wrong one accepts the false one | audited runs of it with 7 and 8 | plain"
  for (name, q, bad, good) in cases do
    let r (a : Bool) (S : Prog) (k : Int) := runWith a S 9 0 [.int k]
    let sh : End → String | .broken => "broken" | .timeout => "timeout" | .done _ => "done" | .fault _ => "fault"
    IO.println s!"{name} | {accepts good} {accepts bad} | {accepts (q.prog bad)} | {sh (r true bad 7)} {sh (r true bad 8)} | {sh (r false bad 7)}"

/-! ## Measures can be replaced by anything, and all statements about source programs stay true -/

section
variable (g : Option Spec → Option Spec)

def redec : Exp → Exp
  | .pair a b => .pair (redec a) (redec b)
  | .fst a => .fst (redec a)
  | .snd a => .snd (redec a)
  | .inl t a => .inl t (redec a)
  | .inr t a => .inr t (redec a)
  | .case t e p q a b => .case t (redec e) p q (redec a) (redec b)
  | .prim p a => .prim p (redec a)
  | .and a b => .and (redec a) (redec b)
  | .or a b => .or (redec a) (redec b)
  | .ite t c a b => .ite t (redec c) (redec a) (redec b)
  | .seq a b => .seq (redec a) (redec b)
  | .assign p a => .assign p (redec a)
  | .store p a => .store p (redec a)
  | .loop c i d b => .loop (redec c) i (g d) (redec b)
  | .ret t a => .ret t (redec a)
  | .assert c => .assert (redec c)
  | .call f a => .call f (redec a)
  | .at l a => .at l (redec a)
  | e => e

theorem redec_run (call holds n) : ∀ e : Exp, (redec g e).run call holds n = e.run call holds n := by
  intro e
  induction e <;> funext env <;> simp_all [redec, Exp.run]

def redecs (S : Prog) : Prog := S.map fun f => { f with body := redec g f.body }

theorem redecs_run (a : Bool) (S : Prog) : ∀ n i args, runWith a (redecs g S) n i args = runWith a S n i args
  | 0, _, _ => rfl
  | n + 1, i, args => by
    have h : runWith a (redecs g S) n = runWith a S n := by funext i args; exact redecs_run a S n i args
    have hs : (redecs g S)[i]? = (S[i]?).map fun f => { f with body := redec g f.body } := by simp [redecs]
    simp only [runWith, h, hs]
    cases S[i]? with
    | none => rfl
    | some f => simp only [Option.map_some, redec_run]; rfl

/-- `source_claims`, for a checker whose lowering replaces the measure of every loop by whatever `g` says. -/
theorem claims_redec {S : Prog} {cs : List Cert} (h : (redecs g S).check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    {args : List Val} (ha : Src.argsFit args f.params = true) (hreq : f.pre args) (n : Nat) :
    runWith true S n i args ≠ .broken ∧ runWith true S n i args = runFn S n i args := by
  have := source_claims h (i := i) (f := { f with body := redec g f.body }) (by simp [redecs, hf]) ha hreq n
  simpa only [runFn, redecs_run] using this

theorem total_redec {S : Prog} {cs : List Cert} (h : (redecs g S).check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hd : f.dec.isSome = true) {args : List Val} (ha : Src.argsFit args f.params = true) (hreq : f.pre args) :
    ∃ n v, runFn S n i args = .done v ∧ v.hasTy f.ret = true ∧ f.post args v := by
  have := source_total h (i := i) (f := { f with body := redec g f.body }) (by simp [redecs, hf]) hd ha hreq
  simpa only [runFn, redecs_run, Fn.post] using this
end

/-! ## A run that never ends: the audit finds the claim, given enough fuel -/

def forever (p : Spec) : Prog := [fn [byte] (body [.loop (.lit 1) p none (set 1 1)])]
example : runFn (forever (is 1 0)) 9 0 [.int 7] = .timeout ∧ runWith true (forever (is 1 0)) 1 0 [.int 7] = .timeout
    ∧ runWith true (forever (is 1 0)) 2 0 [.int 7] = .timeout ∧ runWith true (forever (is 1 0)) 3 0 [.int 7] = .broken := by decide +kernel
/-- After a call that never returns nothing is evaluated. -/
def spin : Prog := [fn [] (body [.call 1 (.pair (.var 0) .unit), .prove (.lit 0)]), fn [] (.call 1 (.pair (.var 0) .unit)) (.lit 1) (.lit 0)]
#eval (accepts spin, runWith true spin 9 0 [.int 7])
/-- `f` calls `g(300)`, and `g` takes a byte and ensures `x <= 255`. The conclusions of `source_sound` and `source_claims`
hold for `f`, and those for `g` too (its arguments have to fit). Still, the call inside returns with a false `ensures`. -/
def wide : Prog := [fn [] (.call 1 (.pair (.lit 300) .unit)), fn [] (.lit 7) (.lit 1) (.cmp .le (.var 0) (.lit 255))]
example : runWith true wide 9 0 [.int 7] = .done (.int 7) ∧ runFn wide 9 0 [.int 7] = .done (.int 7)
    ∧ (Spec.eval { vars := [.int 300], old := [.int 300], result := .int 7 } (.cmp .le (.var 0) (.lit 255))).truth = false := by decide +kernel
#eval (wide.lower.map (·.ok))
end Troth.Src.Attack
#print axioms Troth.Src.Attack.claims_redec
#print axioms Troth.Src.Attack.total_redec
