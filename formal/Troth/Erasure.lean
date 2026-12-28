import Troth.Semantics

/-!
# Troth Core: proof erasure

Contracts, loop invariants and `prove` have no effect on execution: replacing all of them by
`true` gives the same run, step for step.
-/

namespace Troth

def Stmt.erase : Stmt → Stmt
  | .seq s t => .seq s.erase t.erase
  | .ite l b s t => .ite l b s.erase t.erase
  | .while l b _ _ s => .while l b (.lit true) none s.erase
  | .prove l _ => .prove l (.lit true)
  | s => s

def Fn.erase (f : Fn) : Fn :=
  { f with req := .lit true, ens := .lit true, dec := none, body := f.body.erase }

def Prog.erase (P : Prog) : Prog := P.map Fn.erase

def Kont.erase : Kont → Kont
  | .stop => .stop
  | .seq s k => .seq s.erase k.erase
  | .frame xs σ k => .frame xs σ k.erase

def Config.erase : Config → Config
  | .run s k σ => .run s.erase k.erase σ
  | c => c

theorem unwind_erase (vs : List Val) : ∀ k : Kont, unwind vs k.erase = (unwind vs k).erase
  | .stop => rfl
  | .seq _ k => unwind_erase vs k
  | .frame xs σ k => by
    simp only [Kont.erase, unwind]
    split <;> rfl

theorem step_erase (P : Prog) (c : Config) : step P.erase c.erase = (step P c).erase := by
  match c with
  | .done _ | .fault _ => rfl
  | .run s k σ =>
    cases s with
    | skip => cases k <;> rfl
    | assign l x e => simp only [Config.erase, Stmt.erase, step]; split <;> rfl
    | assignB l x b => simp only [Config.erase, Stmt.erase, step]; split <;> rfl
    | fill l a e i =>
      simp only [Config.erase, Stmt.erase, step]
      split
      · rfl
      · split <;> rfl
    | store l a i e =>
      simp only [Config.erase, Stmt.erase, step]
      split
      · rfl
      · split
        · rfl
        · split
          · split <;> rfl
          · rfl
    | seq s t => rfl
    | ite l b s t => simp only [Config.erase, Stmt.erase, step]; split <;> rfl
    | «while» l b inv dec s => simp only [Config.erase, Stmt.erase, step]; split <;> rfl
    | assert l b => simp only [Config.erase, Stmt.erase, step]; split <;> rfl
    | prove l p => rfl
    | call l xs f args =>
      simp only [Config.erase, Stmt.erase, step, Prog.erase, List.getElem?_map]
      cases evalArgs σ args with
      | error e => rfl
      | ok vs =>
        cases P[f]? with
        | none => rfl
        | some fd => simp only [Option.map_some, Fn.erase]; split <;> rfl
    | ret l es =>
      simp only [Config.erase, Stmt.erase, step]
      split
      · exact unwind_erase _ k
      · rfl

/-- **Proof erasure.** -/
theorem erasure (P : Prog) : ∀ (n : Nat) (c : Config), runN P.erase n c.erase = (runN P n c).erase
  | 0, _ => rfl
  | n + 1, c => by rw [runN, runN, step_erase, erasure P n]

end Troth
