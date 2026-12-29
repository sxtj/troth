/-!
# `&mut` parameters: by reference and by value

A small model for docs/design/MUTABLE_REFERENCES.md. It isn't part of `formal/`, and nobody but its author has
reviewed it. Check it in `formal/` with `lean ../research/models/MutRef.lean` (Lean 4.37.1, no Mathlib).

One language, two semantics:

- `runV` has no memory. A call copies the values of its `&mut` places in, and copies the final values out.
- `runR` has one memory and passes addresses. A write through a `&mut` parameter is a write to the caller's data.

`agree` says that both give the same result, or the same fault, if the places of every call are apart.
`unchecked` says that the check at run time, if it never fires, changes nothing.
`overlap_differs` shows that they don't if two places overlap and nothing checks it.

Left out: effects inside expressions, early return, types, integer ranges, and passing by-value arguments by address.
-/

namespace MutRef

/-! ## Values and paths -/

/-- A `node` is a pair, a struct or an array. The memory and the variables of a function are nodes too. -/
inductive Val where
  | int (n : Int)
  | node (vs : List Val)
  deriving Repr, Inhabited

/-- Which component to take at each level, from the outside in. -/
abbrev Path := List Nat

def Val.get : Val → Path → Option Val
  | v, [] => some v
  | .node vs, i :: p => match vs[i]? with | some v => v.get p | none => none
  | .int _, _ :: _ => none

/-- Replaces what is at a path. Nothing changes if there is nothing. -/
def Val.set : Val → Path → Val → Val
  | _, [], w => w
  | .node vs, i :: p, w => match vs[i]? with | some v => .node (vs.set i (v.set p w)) | none => .node vs
  | .int n, _ :: _, _ => .int n

/-- Neither path is a prefix of the other. If they aren't apart, the places overlap. -/
def apart : Path → Path → Bool
  | i :: p, j :: q => i != j || apart p q
  | _, _ => false

def allApart : List Path → Bool
  | [] => true
  | p :: ps => ps.all (apart p) && allApart ps

def writes : Val → List Path → List Val → Val
  | M, p :: ps, w :: ws => writes (M.set p w) ps ws
  | M, _, _ => M

def Val.kids : Val → List Val
  | .node vs => vs
  | .int _ => []

theorem kids_node (vs : List Val) : (Val.node vs).kids = vs := rfl

/-! ## The language -/

/-- Why a run has no result. -/
inductive Stop where
  | bounds | assert | stuck
  /-- Two `&mut` places of a call overlap. -/
  | alias
  | timeout
  deriving Repr, DecidableEq

inductive Exp where
  | lit (n : Int)
  | var (x : Nat)
  | pair (a b : Exp)
  /-- Field `i` of a struct, if `i` is a literal, or element `i` of an array. -/
  | at (a i : Exp)
  | add (a b : Exp)

inductive Place where
  | var (x : Nat)
  | at (p : Place) (i : Exp)

inductive Stmt where
  | assign (p : Place) (e : Exp)
  | seq (s t : Stmt)
  | ite (e : Exp) (s t : Stmt)
  | loop (e : Exp) (s : Stmt)
  | assert (e : Exp)
  /-- `dst = f(args, &mut muts)`. -/
  | call (dst : Place) (f : Nat) (args : List Exp) (muts : List Place)

/-- The variables are the by-value parameters and then the `&mut` ones. Further locals are extra arguments. -/
structure Fn where
  body : Stmt
  ret : Exp

/-- How a semantics reads a variable or a part of one. The first number of the path is the variable. -/
abbrev Reader := Path → Option Val

def toInt : Val → Except Stop Int
  | .int n => .ok n
  | .node _ => .error .stuck

def orStop (e : Stop) : Option Val → Except Stop Val
  | some v => .ok v
  | none => .error e

def index (v : Val) (i : Int) : Except Stop Val :=
  if i < 0 then .error .bounds else orStop .bounds (v.get [i.toNat])

def Exp.eval (rd : Reader) : Exp → Except Stop Val
  | .lit n => .ok (.int n)
  | .var x => orStop .stuck (rd [x])
  | .pair a b => do return .node [← a.eval rd, ← b.eval rd]
  | .at a i => do index (← a.eval rd) (← toInt (← i.eval rd))
  | .add a b => do return .int ((← toInt (← a.eval rd)) + (← toInt (← b.eval rd)))

/-- The path of a place. Indices are evaluated here, once. -/
def Place.path (rd : Reader) : Place → Except Stop Path
  | .var x => .ok [x]
  | .at p i => do
    let q ← p.path rd
    let n ← toInt (← i.eval rd)
    if n < 0 then .error .bounds else return q ++ [n.toNat]

/-- Writes `w` at `p` if something is there now. `rd` and `addr` say what a path means. -/
def write (rd : Reader) (addr : Path → Path) (M : Val) (p : Path) (w : Val) : Except Stop Val :=
  match rd p with
  | some _ => .ok (M.set (addr p) w)
  | none => .error .bounds

/-- What a call needs before the callee starts: where the result goes, the arguments, the `&mut` places and what is
there. The places are read last, so the arguments may read them too. -/
def prepare (check : Bool) (rd : Reader) (dst : Place) (args : List Exp) (muts : List Place) :
    Except Stop (Path × List Val × List Path × List Val) := do
  let d ← dst.path rd
  let vs ← args.mapM (·.eval rd)
  let qs ← muts.mapM (·.path rd)
  let ws ← qs.mapM fun q => orStop .bounds (rd q)
  if check && !allApart qs then .error .alias else return (d, vs, qs, ws)

/-! ## By value -/

/-- `E` holds the values of the variables. -/
def Val.look (E : Val) : Reader
  | [] => none
  | p => E.get p

/-- `n` is the fuel. If `check` is false, overlapping places are copied out from left to right. -/
def runV (check : Bool) (P : List Fn) : Nat → Stmt → Val → Except Stop Val
  | 0, _, _ => .error .timeout
  | n + 1, s, E =>
    match s with
    | .assign p e => do
      let q ← p.path E.look
      let v ← e.eval E.look
      write E.look id E q v
    | .seq s t => do runV check P n t (← runV check P n s E)
    | .ite e s t => do if (← toInt (← e.eval E.look)) != 0 then runV check P n s E else runV check P n t E
    | .loop e s => do
      if (← toInt (← e.eval E.look)) != 0 then runV check P n (.loop e s) (← runV check P n s E) else return E
    | .assert e => do if (← toInt (← e.eval E.look)) != 0 then return E else .error .assert
    | .call dst f args muts => do
      let (d, vs, qs, ws) ← prepare check E.look dst args muts
      match P[f]? with
      | none => .error .stuck
      | some fd =>
        let F ← runV check P n fd.body (.node (vs ++ ws))
        let r ← fd.ret.eval F.look
        let E' := writes E qs (F.kids.drop vs.length)
        write E'.look id E' d r

/-! ## By reference -/

/-- `ρ` has the address of each variable. -/
def look (ρ : List Path) (M : Val) : Reader
  | [] => none
  | x :: p => match ρ[x]? with | some a => M.get (a ++ p) | none => none

def addr (ρ : List Path) : Path → Path
  | [] => []
  | x :: p => ρ.getD x [] ++ p

/-- New cells at the end of the memory. -/
def Val.push : Val → List Val → Val
  | .node cs, vs => .node (cs ++ vs)
  | v, _ => v

/-- Keeps the first `k` cells. -/
def Val.pop : Val → Nat → Val
  | .node cs, k => .node (cs.take k)
  | v, _ => v

def fresh (k n : Nat) : List Path := (List.range n).map fun i => [k + i]

def runR (check : Bool) (P : List Fn) : Nat → Stmt → List Path → Val → Except Stop Val
  | 0, _, _, _ => .error .timeout
  | n + 1, s, ρ, M =>
    match s with
    | .assign p e => do
      let q ← p.path (look ρ M)
      let v ← e.eval (look ρ M)
      write (look ρ M) (addr ρ) M q v
    | .seq s t => do runR check P n t ρ (← runR check P n s ρ M)
    | .ite e s t => do if (← toInt (← e.eval (look ρ M))) != 0 then runR check P n s ρ M else runR check P n t ρ M
    | .loop e s => do
      if (← toInt (← e.eval (look ρ M))) != 0 then runR check P n (.loop e s) ρ (← runR check P n s ρ M) else return M
    | .assert e => do if (← toInt (← e.eval (look ρ M))) != 0 then return M else .error .assert
    | .call dst f args muts => do
      let (d, vs, qs, _) ← prepare check (look ρ M) dst args muts
      match P[f]? with
      | none => .error .stuck
      | some fd =>
        -- Only the by-value arguments get new cells. A `&mut` parameter is the address of the caller's data.
        let ρ' := fresh M.kids.length vs.length ++ qs.map (addr ρ)
        let M' ← runR check P n fd.body ρ' (M.push vs)
        let r ← fd.ret.eval (look ρ' M')
        let M' := M'.pop M.kids.length
        write (look ρ M') (addr ρ) M' d r

/-! ## Paths -/

theorem get_append : ∀ (p q : Path) (v : Val), v.get (p ++ q) = (v.get p).bind (·.get q)
  | [], _, _ => by simp [Val.get]
  | _ :: _, _, .int _ => by simp [Val.get]
  | i :: p, q, .node vs => by
    simp only [List.cons_append, Val.get]
    cases vs[i]? with
    | none => rfl
    | some v => exact get_append p q v

theorem set_append : ∀ (p q : Path) (v u w : Val), v.get p = some u → v.set (p ++ q) w = v.set p (u.set q w)
  | [], _, _, _, _, h => by simp only [Val.get, Option.some.injEq] at h; simp [Val.set, h]
  | _ :: _, _, .int _, _, _, h => by simp [Val.get] at h
  | i :: p, q, .node vs, u, w, h => by
    simp only [List.cons_append, Val.set, Val.get] at h ⊢
    cases hi : vs[i]? with
    | none => rfl
    | some v => rw [hi] at h; simp only [set_append p q v u w h]

theorem set_get : ∀ (p : Path) (v u : Val), v.get p = some u → v.set p u = v
  | [], _, _, h => by simp only [Val.get, Option.some.injEq] at h; simp [Val.set, h]
  | _ :: _, .int _, _, _ => rfl
  | i :: p, .node vs, u, h => by
    simp only [Val.set, Val.get] at h ⊢
    cases hi : vs[i]? with
    | none => rfl
    | some v =>
      rw [hi] at h
      simp only [set_get p v u h]
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hi
      rw [← he, List.set_getElem_self]

theorem get_set : ∀ (p : Path) (v u w : Val), v.get p = some u → (v.set p w).get p = some w
  | [], _, _, _, _ => by simp [Val.set, Val.get]
  | _ :: _, .int _, _, _, h => by simp [Val.get] at h
  | i :: p, .node vs, u, w, h => by
    simp only [Val.set, Val.get] at h ⊢
    cases hi : vs[i]? with
    | none => simp [hi] at h
    | some v =>
      rw [hi] at h
      have hl := (List.getElem?_eq_some_iff.1 hi).1
      simp only [Val.get, List.getElem?_set_self hl]
      exact get_set p v u w h

theorem set_set : ∀ (p : Path) (v u w : Val), (v.set p u).set p w = v.set p w
  | [], _, _, _ => by simp [Val.set]
  | _ :: _, .int _, _, _ => rfl
  | i :: p, .node vs, u, w => by
    simp only [Val.set]
    cases hi : vs[i]? with
    | none => simp [Val.set, hi]
    | some v =>
      have hl := (List.getElem?_eq_some_iff.1 hi).1
      simp only [Val.set, List.getElem?_set_self hl, set_set p v u w, List.set_set]

theorem apart_comm : ∀ p q : Path, apart p q = apart q p
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | i :: p, j :: q => by simp only [apart, apart_comm p q, bne_comm]

theorem get_set_apart : ∀ (p q : Path) (v w : Val), apart p q = true → (v.set p w).get q = v.get q
  | [], _, _, _, h => by simp [apart] at h
  | _ :: _, [], _, _, h => by simp [apart] at h
  | _ :: _, _ :: _, .int _, _, _ => rfl
  | i :: p, j :: q, .node vs, w, h => by
    simp only [Val.set]
    cases hi : vs[i]? with
    | none => rfl
    | some v =>
      simp only [Val.get]
      by_cases hij : i = j
      · subst hij
        have hl := (List.getElem?_eq_some_iff.1 hi).1
        simp only [apart, bne_self_eq_false, Bool.false_or] at h
        simp only [List.getElem?_set_self hl, hi, get_set_apart p q v w h]
      · rw [List.getElem?_set_ne hij]

theorem set_comm : ∀ (p q : Path) (v a b : Val), apart p q = true → (v.set p a).set q b = (v.set q b).set p a
  | [], _, _, _, _, h => by simp [apart] at h
  | _ :: _, [], _, _, _, h => by simp [apart] at h
  | _ :: _, _ :: _, .int _, _, _, _ => rfl
  | i :: p, j :: q, .node vs, a, b, h => by
    by_cases hij : i = j
    · subst hij
      simp only [apart, bne_self_eq_false, Bool.false_or] at h
      cases hi : vs[i]? with
      | none => simp [Val.set, hi]
      | some v =>
        have hl := (List.getElem?_eq_some_iff.1 hi).1
        simp only [Val.set, hi, List.getElem?_set_self hl, List.set_set, set_comm p q v a b h]
    · cases hi : vs[i]? <;> cases hj : vs[j]? <;>
        simp [Val.set, hi, hj, List.getElem?_set_ne hij, List.getElem?_set_ne (Ne.symm hij), List.set_comm _ _ hij]

theorem apart_append : ∀ (a p q : Path), apart (a ++ p) (a ++ q) = apart p q
  | [], _, _ => rfl
  | i :: a, p, q => by simp [apart, apart_append a p q]

theorem apart_extend : ∀ (a b p q : Path), apart a b = true → apart (a ++ p) (b ++ q) = true
  | [], _, _, _, h => by simp [apart] at h
  | _ :: _, [], _, _, h => by simp [apart] at h
  | i :: a, j :: b, p, q, h => by
    simp only [List.cons_append, apart, Bool.or_eq_true] at h ⊢
    exact h.imp id (apart_extend a b p q)

/-! ## Several writes -/

abbrev Apart (ρ : List Path) : Prop := ρ.Pairwise fun a b => apart a b = true

theorem allApart_iff : ∀ ps : List Path, allApart ps = true ↔ Apart ps
  | [] => by simp [allApart, Apart]
  | p :: ps => by simp [allApart, Apart, ← allApart_iff ps, List.pairwise_cons]

theorem writes_set {a : Path} {w : Val} : ∀ {ρ : List Path} {us : List Val} {M : Val}, (∀ b ∈ ρ, apart a b = true) →
    (writes M ρ us).set a w = writes (M.set a w) ρ us
  | [], _, _, _ => by simp [writes]
  | _ :: _, [], _, _ => by simp [writes]
  | b :: ρ, u :: us, M, h => by
    simp only [writes]
    rw [writes_set fun c hc => h c (List.mem_cons_of_mem _ hc), set_comm b a]
    rw [apart_comm]; exact h b List.mem_cons_self

theorem writes_get {a : Path} : ∀ {ρ : List Path} {us : List Val} {M : Val}, (∀ b ∈ ρ, apart b a = true) →
    (writes M ρ us).get a = M.get a
  | [], _, _, _ => by simp [writes]
  | _ :: _, [], _, _ => by simp [writes]
  | b :: ρ, u :: us, M, h => by
    simp only [writes]
    rw [writes_get fun c hc => h c (List.mem_cons_of_mem _ hc), get_set_apart b a _ _ (h b List.mem_cons_self)]

theorem writes_writes : ∀ {ρ : List Path} {us ws : List Val} {M : Val}, Apart ρ → us.length = ρ.length →
    ws.length = ρ.length → writes (writes M ρ us) ρ ws = writes M ρ ws
  | [], _, _, _, _, _, _ => by simp [writes]
  | a :: ρ, u :: us, w :: ws, M, h, h1, h2 => by
    rw [Apart, List.pairwise_cons] at h
    simp only [writes]
    rw [writes_set h.1, set_set, writes_writes h.2 (by simpa using h1) (by simpa using h2)]

/-- The addresses `ρ` hold the values `vs`. -/
abbrev Holds (M : Val) (ρ : List Path) (vs : List Val) : Prop := ρ.map M.get = vs.map some

theorem Holds.length {M : Val} {ρ : List Path} {vs : List Val} (h : Holds M ρ vs) : vs.length = ρ.length := by
  have := congrArg List.length h
  simpa using this.symm

theorem Holds.set {a : Path} {w : Val} {M : Val} {ρ : List Path} {vs : List Val} (h : Holds M ρ vs)
    (ha : ∀ b ∈ ρ, apart a b = true) : Holds (M.set a w) ρ vs := by
  rw [Holds, ← h]
  exact List.map_congr_left fun b hb => get_set_apart a b M w (ha b hb)

theorem writes_self : ∀ {ρ : List Path} {vs : List Val} {M : Val}, Holds M ρ vs → writes M ρ vs = M
  | [], _, _, _ => by simp [writes]
  | _ :: _, [], _, _ => by simp [writes]
  | a :: ρ, v :: vs, M, h => by
    simp only [Holds, List.map_cons, List.cons.injEq] at h
    simp only [writes, set_get a M v h.1]
    exact writes_self h.2

theorem Holds.writes : ∀ {ρ : List Path} {vs us : List Val} {M : Val}, Holds M ρ vs → Apart ρ → us.length = vs.length →
    Holds (writes M ρ us) ρ us
  | [], [], [], _, _, _, _ => by simp [Holds]
  | a :: ρ, v :: vs, u :: us, M, h, ha, hl => by
    have ht : Holds M ρ vs := by simp only [Holds, List.map_cons, List.cons.injEq] at h; exact h.2
    simp only [Holds, List.map_cons, List.cons.injEq] at h
    rw [Apart, List.pairwise_cons] at ha
    simp only [Holds, MutRef.writes, List.map_cons, List.cons.injEq]
    refine ⟨?_, (ht.set ha.1).writes ha.2 (by simpa using hl)⟩
    rw [writes_get fun b hb => by rw [apart_comm]; exact ha.1 b hb, get_set a M v u h.1]

/-- Writing one of the addresses is writing all of them, the others with what they hold. -/
theorem writes_one : ∀ {ρ : List Path} {vs : List Val} {M : Val} {x : Nat} {a : Path} {w : Val}, Holds M ρ vs → Apart ρ →
    ρ[x]? = some a → writes M ρ (vs.set x w) = M.set a w
  | b :: ρ, v :: vs, M, 0, a, w, h, ha, hx => by
    simp only [Holds, List.map_cons, List.cons.injEq] at h
    rw [Apart, List.pairwise_cons] at ha
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    simp only [List.set_cons_zero, writes]
    exact writes_self (Holds.set h.2 ha.1)
  | b :: ρ, v :: vs, M, x + 1, a, w, h, ha, hx => by
    simp only [Holds, List.map_cons, List.cons.injEq] at h
    rw [Apart, List.pairwise_cons] at ha
    simp only [List.getElem?_cons_succ] at hx
    simp only [List.set_cons_succ, writes, set_get b M v h.1]
    exact writes_one h.2 ha.2 hx

/-! ## Frames -/

/-- In the memory `M`, the variables at the addresses `ρ` have the values `vs`. -/
structure Frame (ρ : List Path) (M : Val) (vs : List Val) : Prop where
  isNode : ∃ cs, M = .node cs
  nonempty : ∀ a ∈ ρ, a ≠ []
  apart : Apart ρ
  holds : Holds M ρ vs

variable {ρ : List Path} {M : Val} {vs : List Val}

theorem Holds.get (h : Holds M ρ vs) (x : Nat) : vs[x]? = ρ[x]?.bind M.get := by
  have h := congrArg (·[x]?) h
  simp only [List.getElem?_map] at h
  cases hr : ρ[x]? <;> cases hv : vs[x]? <;> simp_all

theorem Frame.look (F : Frame ρ M vs) : look ρ M = (Val.node vs).look := by
  funext q
  cases q with
  | nil => rfl
  | cons x p =>
    have h := F.holds.get x
    simp only [MutRef.look, Val.look, Val.get, h]
    cases ρ[x]? with
    | none => rfl
    | some a => simp only [Option.bind_some, get_append]; cases M.get a <;> rfl

/-- The frame after its variables got the values `us`. -/
theorem Frame.writes (F : Frame ρ M vs) {us : List Val} (h : us.length = vs.length) : Frame ρ (writes M ρ us) us := by
  refine ⟨?_, F.nonempty, F.apart, F.holds.writes F.apart h⟩
  obtain ⟨cs, rfl⟩ := F.isNode
  have key : ∀ (ρ : List Path) (us cs : List Val), (∀ a ∈ ρ, a ≠ []) → ∃ ds, MutRef.writes (.node cs) ρ us = .node ds := by
    intro ρ
    induction ρ with
    | nil => intro us cs _; exact ⟨cs, by simp [MutRef.writes]⟩
    | cons a ρ ih =>
      intro us cs h
      cases us with
      | nil => exact ⟨cs, by simp [MutRef.writes]⟩
      | cons u us =>
        cases a with
        | nil => exact absurd rfl (h [] List.mem_cons_self)
        | cons i p =>
          simp only [MutRef.writes, Val.set]
          cases cs[i]? <;> exact ih us _ fun a ha => h a (List.mem_cons_of_mem _ ha)
  exact key ρ us cs F.nonempty

/-- One write in the environment is one write in memory. -/
theorem Frame.set (F : Frame ρ M vs) {q : Path} {v w : Val} (h : (Val.node vs).look q = some v) :
    ∃ us, (Val.node vs).set q w = .node us ∧ us.length = vs.length ∧ M.set (addr ρ q) w = MutRef.writes M ρ us := by
  cases q with
  | nil => simp [Val.look] at h
  | cons x p =>
    simp only [Val.look, Val.get] at h
    cases hx : vs[x]? with
    | none => simp [hx] at h
    | some u =>
      have hg := F.holds.get x
      rw [hx] at hg
      cases hr : ρ[x]? with
      | none => simp [hr] at hg
      | some a =>
        simp only [hr, Option.bind_some] at hg
        refine ⟨vs.set x (u.set p w), by simp [Val.set, hx], by simp, ?_⟩
        rw [writes_one F.holds F.apart hr, addr, List.getD_eq_getElem?_getD, hr, Option.getD_some, set_append a p M u w hg.symm]

theorem Frame.write (F : Frame ρ M vs) {q : Path} {w : Val} :
    match write (Val.node vs).look id (.node vs) q w with
    | .ok E => ∃ us, E = .node us ∧ us.length = vs.length ∧ write (MutRef.look ρ M) (addr ρ) M q w = .ok (MutRef.writes M ρ us)
    | .error e => write (MutRef.look ρ M) (addr ρ) M q w = .error e := by
  simp only [MutRef.write, F.look]
  cases h : (Val.node vs).look q with
  | none => rfl
  | some v =>
    obtain ⟨us, h1, h2, h3⟩ := F.set (w := w) h
    exact ⟨us, h1, h2, by rw [h3]⟩

/-- The writes of the callee through addresses are the copies out. -/
theorem Frame.copyOut : ∀ {qs : List Path} {ws : List Val} {M : Val} {vs : List Val}, Frame ρ M vs → Apart qs →
    (∀ q ∈ qs, ((Val.node vs).look q).isSome) →
    ∃ us, MutRef.writes (.node vs) qs ws = .node us ∧ us.length = vs.length ∧
      MutRef.writes M (qs.map (addr ρ)) ws = MutRef.writes M ρ us
  | [], ws, M, vs, F, _, _ => ⟨vs, by simp [MutRef.writes], rfl, by simp [MutRef.writes, writes_self F.holds]⟩
  | _ :: _, [], M, vs, F, _, _ => ⟨vs, by simp [MutRef.writes], rfl, by simp [MutRef.writes, writes_self F.holds]⟩
  | q :: qs, w :: ws, M, vs, F, ha, hq => by
    rw [Apart, List.pairwise_cons] at ha
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hq q List.mem_cons_self)
    obtain ⟨us, h1, h2, h3⟩ := F.set (w := w) hv
    have hq' : ∀ r ∈ qs, ((Val.node us).look r).isSome := by
      intro r hr
      have h := hq r (List.mem_cons_of_mem _ hr)
      cases r with
      | nil => simp [Val.look] at h
      | cons x p =>
        show ((Val.node us).get (x :: p)).isSome = true
        rw [← h1, get_set_apart q _ _ _ (ha.1 _ hr)]
        exact h
    obtain ⟨us', h4, h5, h6⟩ := Frame.copyOut (ws := ws) (F.writes h2) ha.2 hq'
    have hl := F.holds.length
    refine ⟨us', by simp only [MutRef.writes, h1, h4], by omega, ?_⟩
    simp only [List.map_cons, MutRef.writes, h3, h6]
    exact writes_writes F.apart (by omega) (by omega)

/-! ## The callee's frame -/

theorem head_lt {cs : List Val} {i : Nat} {p : Path} {v : Val} (h : (Val.node cs).get (i :: p) = some v) : i < cs.length := by
  simp only [Val.get] at h
  cases hi : cs[i]? with
  | none => simp [hi] at h
  | some _ => exact (List.getElem?_eq_some_iff.1 hi).1

theorem get_push {cs vs : List Val} {i : Nat} {p : Path} (h : i < cs.length) :
    (Val.node (cs ++ vs)).get (i :: p) = (Val.node cs).get (i :: p) := by
  simp only [Val.get, List.getElem?_append_left h]

theorem look_addr (F : Frame ρ M vs) {q : Path} {v : Val} (h : (Val.node vs).look q = some v) :
    M.get (addr ρ q) = some v ∧ addr ρ q ≠ [] := by
  rw [← F.look] at h
  cases q with
  | nil => simp [MutRef.look] at h
  | cons x p =>
    simp only [MutRef.look] at h
    cases hr : ρ[x]? with
    | none => simp [hr] at h
    | some a =>
      rw [hr] at h
      simp only [addr, List.getD_eq_getElem?_getD, hr, Option.getD_some]
      exact ⟨h, by simp [F.nonempty a (List.mem_of_getElem? hr)]⟩

theorem apart_addr (F : Frame ρ M vs) {q r : Path} {v w : Val} (hq : (Val.node vs).look q = some v)
    (hr : (Val.node vs).look r = some w) (h : apart q r = true) : apart (addr ρ q) (addr ρ r) = true := by
  rw [← F.look] at hq hr
  cases q with
  | nil => simp [apart] at h
  | cons x p =>
    cases r with
    | nil => simp [apart] at h
    | cons y s =>
      simp only [MutRef.look] at hq hr
      cases hx : ρ[x]? with
      | none => simp [hx] at hq
      | some a =>
        cases hy : ρ[y]? with
        | none => simp [hy] at hr
        | some b =>
          simp only [addr, List.getD_eq_getElem?_getD, hx, hy, Option.getD_some]
          by_cases hxy : x = y
          · subst hxy
            rw [hx, Option.some.injEq] at hy
            subst hy
            rw [apart_append]
            simpa [apart] using h
          · apply apart_extend
            obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.1 hx
            obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.1 hy
            subst ex ey
            have hp := List.pairwise_iff_getElem.1 F.apart
            rcases Nat.lt_or_gt_of_ne hxy with hlt | hlt
            · exact hp x y lx ly hlt
            · rw [apart_comm]; exact hp y x ly lx hlt

theorem Frame.callee (F : Frame ρ M vs) {qs : List Path} {as ws : List Val} (ha : Apart qs)
    (hq : qs.map (Val.node vs).look = ws.map some) :
    Frame (fresh M.kids.length as.length ++ qs.map (addr ρ)) (M.push as) (as ++ ws) := by
  obtain ⟨cs, rfl⟩ := F.isNode
  have at_q : ∀ q ∈ qs, ∃ v, (Val.node vs).look q = some v := by
    intro q h
    have : (Val.node vs).look q ∈ ws.map some := by rw [← hq]; exact List.mem_map_of_mem h
    obtain ⟨v, _, h⟩ := List.mem_map.1 this
    exact ⟨v, h.symm⟩
  have heads : ∀ q ∈ qs, ∃ i p, addr ρ q = i :: p ∧ i < cs.length := by
    intro q h
    obtain ⟨v, hv⟩ := at_q q h
    obtain ⟨h1, h2⟩ := look_addr F hv
    cases hp : addr ρ q with
    | nil => exact absurd hp h2
    | cons i p => rw [hp] at h1; exact ⟨i, p, rfl, head_lt h1⟩
  simp only [Val.kids, Val.push]
  refine ⟨⟨_, rfl⟩, ?_, ?_, ?_⟩
  · intro a h
    simp only [fresh, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, _, rfl⟩ | ⟨q, h, rfl⟩
    · simp
    · obtain ⟨v, hv⟩ := at_q q h
      exact (look_addr F hv).2
  · rw [Apart, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [fresh, List.pairwise_map]
      exact List.pairwise_lt_range.imp fun h => by simp [MutRef.apart]; omega
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {q r} h1 h2 h => ?_) ha
      obtain ⟨v, hv⟩ := at_q q h1
      obtain ⟨w, hw⟩ := at_q r h2
      exact apart_addr F hv hw h
    · intro a h b h'
      simp only [fresh, List.mem_map, List.mem_range] at h h'
      obtain ⟨i, _, rfl⟩ := h
      obtain ⟨q, h', rfl⟩ := h'
      obtain ⟨j, p, hj, hl⟩ := heads q h'
      simp [hj, MutRef.apart]; omega
  · simp only [Holds, List.map_append]
    congr 1
    · apply List.ext_getElem?
      intro i
      simp only [fresh, List.map_map, List.getElem?_map]
      by_cases hi : i < as.length
      · rw [List.getElem?_range hi]
        simp [Val.get, hi]
      · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (by simpa using hi)]; rfl
    · rw [← hq, List.map_map]
      refine List.map_congr_left fun q h => ?_
      obtain ⟨v, hv⟩ := at_q q h
      obtain ⟨i, p, hj, hl⟩ := heads q h
      have := (look_addr F hv).1
      rw [hj] at this
      simp only [Function.comp, hj, get_push hl, this, hv]

/-- Dropping the callee's cells keeps what it wrote to the caller's. -/
theorem pop_writes {as : List Path} : ∀ {n : Nat} {cs xs us : List Val}, xs.length = n → n ≤ us.length →
    (∀ a ∈ as, ∃ i p, a = i :: p ∧ i < cs.length) →
    (writes (.node (cs ++ xs)) (fresh cs.length n ++ as) us).pop cs.length = writes (.node cs) as (us.drop n) := by
  have old : ∀ (as : List Path) (cs xs us : List Val), (∀ a ∈ as, ∃ i p, a = i :: p ∧ i < cs.length) →
      (writes (.node (cs ++ xs)) as us).pop cs.length = writes (.node cs) as us := by
    intro as
    induction as with
    | nil => intro cs xs us _; simp [writes, Val.pop]
    | cons a as ih =>
      intro cs xs us h
      cases us with
      | nil => simp [writes, Val.pop]
      | cons u us =>
        obtain ⟨i, p, rfl, hi⟩ := h _ List.mem_cons_self
        have hc : cs[i]? = some cs[i] := List.getElem?_eq_getElem hi
        simp only [writes, Val.set, List.getElem?_append_left hi, hc, List.set_append_left _ _ hi]
        have := ih (cs.set i (cs[i].set p u)) xs us fun a ha => by
          obtain ⟨j, q, h1, h2⟩ := h a (List.mem_cons_of_mem _ ha)
          exact ⟨j, q, h1, by simpa using h2⟩
        simpa using this
  -- The writes to the new cells only change the cells after `cs`.
  have new : ∀ (n k : Nat) (cs xs us : List Val), k + n = xs.length → n ≤ us.length → ∃ ys,
      writes (.node (cs ++ xs)) (((List.range' k n).map fun i => [cs.length + i]) ++ as) us
        = writes (.node (cs ++ ys)) as (us.drop n) := by
    intro n
    induction n with
    | zero => intro k cs xs us _ _; exact ⟨xs, by simp⟩
    | succ n ih =>
      intro k cs xs us h1 h2
      cases us with
      | nil => simp at h2
      | cons u us =>
        have hk : k < xs.length := by omega
        obtain ⟨ys, h⟩ := ih (k + 1) cs (xs.set k u) us (by simp; omega) (by simpa using h2)
        refine ⟨ys, ?_⟩
        rw [List.drop_succ_cons, ← h]
        simp only [List.range'_succ, List.map_cons, List.cons_append, writes, Val.set]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
        simp only
        rw [List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left]
  intro n cs xs us h1 h2 h3
  obtain ⟨ys, h⟩ := new n 0 cs xs us (by omega) h2
  rw [fresh, List.range_eq_range', h, old as cs ys _ h3]

/-! ## Agreement -/

theorem mapM_look {rd : Reader} : ∀ {qs : List Path} {ws : List Val},
    qs.mapM (fun q => orStop .bounds (rd q)) = Except.ok ws → qs.map rd = ws.map some
  | [], ws, h => by simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | q :: qs, ws, h => by
    rw [List.mapM_cons] at h
    cases hq : rd q with
    | none => simp [hq, orStop, bind, Except.bind] at h
    | some v =>
      cases hs : qs.mapM (fun q => orStop .bounds (rd q)) with
      | error e => rw [hq, hs] at h; simp [orStop, bind, Except.bind] at h
      | ok vs =>
        rw [hq, hs] at h
        simp only [orStop, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [hq, mapM_look hs]

/-- What a checked `prepare` says about an unchecked one. -/
theorem prepare_ok {rd : Reader} {dst : Place} {args : List Exp} {muts : List Place} {c : Bool} :
    match prepare true rd dst args muts with
    | .ok (d, vs, qs, ws) => prepare c rd dst args muts = .ok (d, vs, qs, ws) ∧ Apart qs ∧ qs.map rd = ws.map some
    | .error e => (e = .alias ∧ c = false) ∨ prepare c rd dst args muts = .error e := by
  simp only [prepare, bind, Except.bind, pure, Except.pure]
  cases dst.path rd with
  | error e => exact .inr rfl
  | ok d =>
    cases args.mapM (·.eval rd) with
    | error e => exact .inr rfl
    | ok vs =>
      cases muts.mapM (·.path rd) with
      | error e => exact .inr rfl
      | ok qs =>
        cases hw : qs.mapM (fun q => orStop .bounds (rd q)) with
        | error e => simp only [hw]; exact .inr trivial
        | ok ws =>
          simp only [hw]
          cases ha : allApart qs with
          | true => simpa using ⟨(allApart_iff qs).1 ha, mapM_look hw⟩
          | false => cases c <;> simp

/-- **By reference is by value.** `runV true` stops with `alias` if two `&mut` places of a call overlap. If it ends
in anything else, then by-reference execution ends in the same way, whether it checks for overlaps (`c`) or not. If
that is a result, the memory is the old one with the final values of the variables written to their addresses, and
nothing else has changed. -/
theorem agree (c : Bool) (P : List Fn) : ∀ (n : Nat) (s : Stmt) {ρ : List Path} {M : Val} {vs : List Val}, Frame ρ M vs →
    match runV true P n s (.node vs) with
    | .ok E => ∃ us, E = .node us ∧ us.length = vs.length ∧ runR c P n s ρ M = .ok (writes M ρ us)
    | .error e => (e = .alias ∧ c = false) ∨ runR c P n s ρ M = .error e := by
  intro n
  induction n with
  | zero => intro s ρ M vs _; exact .inr rfl
  | succ n ih =>
    -- One run after another.
    have next : ∀ {t : Stmt} {ρ : List Path} {M : Val} {vs us : List Val}, Frame ρ M vs → us.length = vs.length →
        match runV true P n t (.node us) with
        | .ok E => ∃ ws, E = .node ws ∧ ws.length = vs.length ∧ runR c P n t ρ (writes M ρ us) = .ok (writes M ρ ws)
        | .error e => (e = .alias ∧ c = false) ∨ runR c P n t ρ (writes M ρ us) = .error e := by
      intro t ρ M vs us F hl
      have h := ih t (F.writes hl)
      cases hr : runV true P n t (.node us) with
      | error e => rw [hr] at h; exact h
      | ok E =>
        rw [hr] at h
        obtain ⟨ws, h1, h2, h3⟩ := h
        have := F.holds.length
        exact ⟨ws, h1, by omega, by rw [h3, writes_writes F.apart (by omega) (by omega)]⟩
    intro s ρ M vs F
    have same : ∃ us, Val.node vs = .node us ∧ us.length = vs.length ∧ (Except.ok M : Except Stop Val) = .ok (writes M ρ us) :=
      ⟨vs, rfl, rfl, by rw [writes_self F.holds]⟩
    cases s with
    | assign p e =>
      simp only [runV, runR, F.look, bind, Except.bind]
      cases p.path (Val.node vs).look with
      | error e => exact .inr rfl
      | ok q =>
        cases e.eval (Val.node vs).look with
        | error e => exact .inr rfl
        | ok v =>
          have h := F.write (q := q) (w := v)
          rw [F.look] at h
          dsimp only
          revert h
          cases write (Val.node vs).look id (.node vs) q v with
          | ok E => intro h; exact h
          | error e => intro h; exact .inr h
    | seq s t =>
      have h := ih s F
      simp only [runV, runR, bind, Except.bind]
      cases hr : runV true P n s (.node vs) with
      | error e =>
        rw [hr] at h
        rcases h with h | h
        · exact .inl h
        · exact .inr (by rw [h])
      | ok E =>
        rw [hr] at h
        obtain ⟨us, rfl, h2, h3⟩ := h
        simp only [h3]
        exact next F h2
    | ite e s t =>
      simp only [runV, runR, F.look, bind, Except.bind]
      cases e.eval (Val.node vs).look with
      | error e => exact .inr rfl
      | ok v =>
        cases hv : toInt v with
        | error e => simp only [hv]; exact .inr trivial
        | ok k =>
          simp only [hv]
          by_cases hk : (k != 0) = true
          · simp only [hk, ite_true]; exact ih s F
          · simp only [hk]; exact ih t F
    | loop e s =>
      simp only [runV, runR, F.look, bind, Except.bind]
      cases e.eval (Val.node vs).look with
      | error e => exact .inr rfl
      | ok v =>
        cases hv : toInt v with
        | error e => simp only [hv]; exact .inr trivial
        | ok k =>
          simp only [hv]
          by_cases hk : (k != 0) = true
          · simp only [hk, ite_true]
            have h := ih s F
            cases hr : runV true P n s (.node vs) with
            | error e =>
              rw [hr] at h
              rcases h with h | h
              · exact .inl h
              · exact .inr (by rw [h])
            | ok E =>
              rw [hr] at h
              obtain ⟨us, rfl, h2, h3⟩ := h
              simp only [h3]
              exact next F h2
          · simp only [hk]; exact same
    | assert e =>
      simp only [runV, runR, F.look, bind, Except.bind]
      cases e.eval (Val.node vs).look with
      | error e => exact .inr rfl
      | ok v =>
        cases hv : toInt v with
        | error e => simp only [hv]; exact .inr trivial
        | ok k =>
          simp only [hv]
          by_cases hk : (k != 0) = true
          · simp only [hk, ite_true]; exact same
          · simp only [hk]; exact .inr rfl
    | call dst f args muts =>
      have hp := prepare_ok (rd := (Val.node vs).look) (dst := dst) (args := args) (muts := muts) (c := c)
      simp only [runV, runR, F.look, bind, Except.bind]
      cases hr : prepare true (Val.node vs).look dst args muts with
      | error e =>
        rw [hr] at hp
        rcases hp with h | h
        · exact .inl h
        · exact .inr (by rw [h])
      | ok r =>
        obtain ⟨d, as, qs, ws⟩ := r
        rw [hr] at hp
        obtain ⟨hp, ha, hq⟩ := hp
        simp only [hp]
        cases P[f]? with
        | none => exact .inr rfl
        | some fd =>
          have F' := F.callee (as := as) ha hq
          have hb := ih fd.body F'
          simp only
          cases hr : runV true P n fd.body (.node (as ++ ws)) with
          | error e =>
            rw [hr] at hb
            rcases hb with h | h
            · exact .inl h
            · exact .inr (by rw [h])
          | ok E =>
            rw [hr] at hb
            obtain ⟨us, rfl, h2, h3⟩ := hb
            simp only [h3, (F'.writes h2).look]
            cases fd.ret.eval (Val.node us).look with
            | error e => exact .inr rfl
            | ok v =>
              simp only
              have some_q : ∀ q ∈ qs, ((Val.node vs).look q).isSome := by
                intro q h
                have : (Val.node vs).look q ∈ ws.map some := by rw [← hq]; exact List.mem_map_of_mem h
                obtain ⟨v, _, h⟩ := List.mem_map.1 this
                rw [← h]; rfl
              obtain ⟨us', h4, h5, h6⟩ := F.copyOut (ws := us.drop as.length) ha some_q
              have hm : (writes (M.push as) (fresh M.kids.length as.length ++ qs.map (addr ρ)) us).pop M.kids.length
                  = writes M ρ us' := by
                rw [← h6]
                obtain ⟨cs, rfl⟩ := F.isNode
                refine pop_writes rfl (by rw [h2]; simp) ?_
                intro a ha
                obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
                obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (some_q q hq)
                obtain ⟨g1, g2⟩ := look_addr F hv
                cases hp : addr ρ q with
                | nil => exact absurd hp g2
                | cons i p => rw [hp] at g1; exact ⟨i, p, rfl, head_lt g1⟩
              simp only [hm, kids_node, h4]
              have h := (F.writes h5).write (q := d) (w := v)
              revert h
              cases write (Val.node us').look id (.node us') d v with
              | error e => intro h; exact .inr h
              | ok E =>
                rintro ⟨ws', h7, h8, h9⟩
                have := F.holds.length
                exact ⟨ws', h7, by omega, by rw [h9, writes_writes F.apart (by omega) (by omega)]⟩

/-! ## Whole programs -/

/-- Each variable in its own cell. -/
theorem Frame.start (vs : List Val) : Frame (fresh 0 vs.length) (.node vs) vs := by
  have F : Frame [] (.node []) [] := ⟨⟨_, rfl⟩, by simp, by simp [Apart], rfl⟩
  simpa [Val.kids, Val.push] using F.callee (qs := []) (as := vs) (ws := []) (by simp [Apart]) rfl

/-- With the same start, both semantics end with exactly the same variables, or with the same fault or timeout. -/
theorem same_outcome (c : Bool) (P : List Fn) (n : Nat) (s : Stmt) (vs : List Val)
    (h : runV true P n s (.node vs) ≠ .error .alias) :
    runR c P n s (fresh 0 vs.length) (.node vs) = runV true P n s (.node vs) := by
  have F := Frame.start vs
  have a := agree c P n s F
  revert a h
  cases runV true P n s (.node vs) with
  | error e =>
    intro h a
    rcases a with ⟨rfl, _⟩ | a
    · exact absurd rfl h
    · exact a
  | ok E =>
    rintro _ ⟨us, rfl, hl, a⟩
    have hw := pop_writes (as := []) (cs := []) (xs := vs) (us := us) rfl (by omega) (by simp)
    -- Writing every cell gives the new cells.
    have key : ∀ (k : Nat) (pre xs us : List Val), pre.length = k → us.length = xs.length →
        writes (.node (pre ++ xs)) ((List.range' k xs.length).map fun i => [i]) us = .node (pre ++ us) := by
      intro k pre xs
      induction xs generalizing k pre with
      | nil => intro us _ h; cases us with | nil => simp [writes] | cons _ _ => simp at h
      | cons x xs ih =>
        intro us hk h
        cases us with
        | nil => simp at h
        | cons u us =>
          have := ih (k + 1) (pre ++ [u]) us (by simp [hk]) (by simpa using h)
          simp only [List.length_cons, List.range'_succ, List.map_cons, writes, Val.set, ← hk]
          simpa [← hk] using this
    rw [a]
    have := key 0 [] vs us rfl hl
    simpa [fresh, List.range_eq_range'] using this

/-! ## A static check -/

/-- The fields of a place, from the outside in. `none` is an index that isn't a literal. -/
def Place.shape : Place → List (Option Nat)
  | .var x => [some x]
  | .at p (.lit n) => p.shape ++ [if n < 0 then none else some n.toNat]
  | .at p _ => p.shape ++ [none]

/-- Certainly apart: before anything unknown matters, both have a different field or literal index. -/
def shapesApart : List (Option Nat) → List (Option Nat) → Bool
  | some i :: p, some j :: q => i != j || shapesApart p q
  | _ :: p, _ :: q => shapesApart p q
  | _, _ => false

def placesApart : List Place → Bool
  | [] => true
  | p :: ps => ps.all (fun q => shapesApart p.shape q.shape) && placesApart ps

def Stmt.static : Stmt → Bool
  | .assign _ _ | .assert _ => true
  | .seq s t | .ite _ s t => s.static && t.static
  | .loop _ s => s.static
  | .call _ _ _ muts => placesApart muts

def Fits : List (Option Nat) → Path → Prop
  | [], [] => True
  | s :: ss, i :: p => (s = none ∨ s = some i) ∧ Fits ss p
  | _, _ => False

theorem Fits.append : ∀ {ss : List (Option Nat)} {p : Path} {s : Option Nat} {i : Nat}, Fits ss p → (s = none ∨ s = some i) →
    Fits (ss ++ [s]) (p ++ [i])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, _, _, h, h' => ⟨h.1, h.2.append h'⟩

theorem Fits.apart : ∀ {ss ts : List (Option Nat)} {p q : Path}, Fits ss p → Fits ts q → shapesApart ss ts = true →
    MutRef.apart p q = true
  | [], _, _, _, _, _, h => by simp [shapesApart] at h
  | _ :: _, [], _, _, _, _, h => by simp [shapesApart] at h
  | s :: ss, t :: ts, i :: p, j :: q, h1, h2, h => by
    have ih := h1.2.apart h2.2
    obtain ⟨h1, _⟩ := h1
    obtain ⟨h2, _⟩ := h2
    cases s <;> cases t <;> simp_all [shapesApart, MutRef.apart]
    exact h.imp id ih

theorem Place.fits {rd : Reader} : ∀ {p : Place} {q : Path}, p.path rd = .ok q → Fits p.shape q
  | .var x, q, h => by simp only [Place.path, Except.ok.injEq] at h; subst h; exact ⟨.inr rfl, trivial⟩
  | .at p i, q, h => by
    simp only [Place.path, bind, Except.bind, pure, Except.pure] at h
    cases hp : p.path rd with
    | error e => simp [hp] at h
    | ok r =>
      have ih := Place.fits hp
      simp only [hp] at h
      cases hv : i.eval rd with
      | error e => simp [hv] at h
      | ok v =>
        simp only [hv] at h
        cases hn : toInt v with
        | error e => simp [hn] at h
        | ok n =>
          simp only [hn] at h
          split at h
          · simp at h
          · simp only [Except.ok.injEq] at h
            subst h
            cases i with
            | lit m =>
              simp only [Exp.eval, Except.ok.injEq] at hv
              subst hv
              simp only [toInt, Except.ok.injEq] at hn
              subst hn
              exact ih.append (.inr (by simp_all))
            | _ => exact ih.append (.inl rfl)

theorem static_apart {rd : Reader} : ∀ {ps : List Place} {qs : List Path}, ps.mapM (·.path rd) = Except.ok qs →
    placesApart ps = true → allApart qs = true := by
  have one : ∀ {p : Place} {q : Path} {ps : List Place} {qs : List Path}, p.path rd = .ok q →
      ps.mapM (·.path rd) = Except.ok qs → (ps.all fun r => shapesApart p.shape r.shape) = true → qs.all (apart q) = true := by
    intro p q ps
    induction ps with
    | nil => intro qs _ h _; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
    | cons r ps ih =>
      intro qs hp h ha
      simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
      cases hr : r.path rd with
      | error e => simp [hr] at h
      | ok u =>
        cases hs : ps.mapM (·.path rd) with
        | error e => simp [hr, hs] at h
        | ok us =>
          simp only [hr, hs, Except.ok.injEq] at h
          subst h
          simp only [List.all_cons, Bool.and_eq_true] at ha ⊢
          exact ⟨(Place.fits hp).apart (Place.fits hr) ha.1, ih hp hs ha.2⟩
  intro ps
  induction ps with
  | nil => intro qs h _; simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
  | cons p ps ih =>
    intro qs h ha
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hp : p.path rd with
    | error e => simp [hp] at h
    | ok q =>
      cases hs : ps.mapM (·.path rd) with
      | error e => simp [hp, hs] at h
      | ok us =>
        simp only [hp, hs, Except.ok.injEq] at h
        subst h
        simp only [placesApart, Bool.and_eq_true] at ha
        simp only [allApart, Bool.and_eq_true]
        exact ⟨one hp hs ha.1, ih hs ha.2⟩

/-! Nothing but the check of a call stops with `alias`. -/

abbrev NoAlias {α : Type} (x : Except Stop α) : Prop := x ≠ .error .alias

theorem NoAlias.bind {α β : Type} {x : Except Stop α} {f : α → Except Stop β} (h : NoAlias x)
    (g : ∀ v, x = .ok v → NoAlias (f v)) : NoAlias (x >>= f) := by
  cases x with
  | error e => intro h'; apply h; simpa [Bind.bind, Except.bind] using h'
  | ok v => exact g v rfl

theorem NoAlias.ok {α : Type} (v : α) : NoAlias (.ok v : Except Stop α) := by simp [NoAlias]

theorem NoAlias.orStop (o : Option Val) {e : Stop} (h : e ≠ .alias) : NoAlias (orStop e o) := by
  cases o <;> simp [NoAlias, MutRef.orStop, h]

theorem NoAlias.toInt (v : Val) : NoAlias (toInt v) := by cases v <;> simp [NoAlias, MutRef.toInt]

theorem NoAlias.mapM {α β : Type} {f : α → Except Stop β} (h : ∀ x, NoAlias (f x)) : ∀ xs : List α, NoAlias (xs.mapM f)
  | [] => by simp [NoAlias, pure, Except.pure]
  | x :: xs => by
    rw [List.mapM_cons]
    exact (h x).bind fun _ _ => (NoAlias.mapM h xs).bind fun _ _ => .ok _

theorem Exp.noAlias {rd : Reader} : ∀ e : Exp, NoAlias (e.eval rd)
  | .lit _ => .ok _
  | .var _ => .orStop _ (by simp)
  | .pair a b => a.noAlias.bind fun _ _ => b.noAlias.bind fun _ _ => .ok _
  | .at a i => a.noAlias.bind fun _ _ => i.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => by
    unfold index; split
    · simp [NoAlias]
    · exact .orStop _ (by simp)
  | .add a b => a.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => b.noAlias.bind fun _ _ =>
    (NoAlias.toInt _).bind fun _ _ => .ok _

theorem Place.noAlias {rd : Reader} : ∀ p : Place, NoAlias (p.path rd)
  | .var _ => .ok _
  | .at p i => p.noAlias.bind fun _ _ => i.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => by
    split
    · simp [NoAlias]
    · exact .ok _

theorem NoAlias.write {rd : Reader} {addr : Path → Path} {M w : Val} {p : Path} : NoAlias (write rd addr M p w) := by
  unfold MutRef.write; split <;> simp [NoAlias]

/-- A program that passes the static check never needs the one at run time. -/
theorem static_noAlias (P : List Fn) (hP : ∀ fd ∈ P, fd.body.static = true) : ∀ (n : Nat) (s : Stmt) (E : Val),
    s.static = true → NoAlias (runV true P n s E) := by
  intro n
  induction n with
  | zero => intro s E _; simp [NoAlias, runV]
  | succ n ih =>
    intro s E hs
    cases s with
    | assign p e => exact p.noAlias.bind fun _ _ => e.noAlias.bind fun _ _ => .write
    | seq s t =>
      simp only [Stmt.static, Bool.and_eq_true] at hs
      exact (ih s E hs.1).bind fun _ _ => ih t _ hs.2
    | ite e s t =>
      simp only [Stmt.static, Bool.and_eq_true] at hs
      refine e.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => ?_
      split
      · exact ih s E hs.1
      · exact ih t E hs.2
    | loop e s =>
      refine e.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => ?_
      split
      · exact (ih s E hs).bind fun _ _ => ih _ _ hs
      · exact .ok _
    | assert e =>
      refine e.noAlias.bind fun _ _ => (NoAlias.toInt _).bind fun _ _ => ?_
      split
      · exact .ok _
      · simp [NoAlias]
    | call dst f args muts =>
      refine NoAlias.bind ?_ ?_
      · refine dst.noAlias.bind fun _ _ => (NoAlias.mapM (fun e => e.noAlias) args).bind fun _ _ =>
          (NoAlias.mapM (fun p => p.noAlias) muts).bind fun qs hq =>
          (NoAlias.mapM (fun _ => .orStop _ (by simp)) qs).bind fun _ _ => ?_
        have : allApart qs = true := static_apart hq hs
        simp [NoAlias, this, pure, Except.pure]
      · rintro ⟨d, vs, qs, ws⟩ _
        cases hf : P[f]? with
        | none => simp [NoAlias]
        | some fd =>
          exact (ih _ _ (hP fd (List.mem_of_getElem? hf))).bind fun _ _ => fd.ret.noAlias.bind fun _ _ => .write

theorem NoAlias.congr {α β : Type} {x y : Except Stop α} {f g : α → Except Stop β} (h : NoAlias (x >>= f))
    (hx : NoAlias x → y = x) (hf : ∀ v, NoAlias (f v) → g v = f v) : y >>= g = x >>= f := by
  cases x with
  | error e =>
    rw [hx (by intro h'; apply h; simpa [Bind.bind, Except.bind] using h')]
    rfl
  | ok v =>
    rw [hx (.ok v)]
    exact hf v h

/-- If no call stops with `alias`, the check made no difference. So this is plain copy-in copy-out. -/
theorem unchecked (P : List Fn) : ∀ (n : Nat) (s : Stmt) (E : Val),
    NoAlias (runV true P n s E) → runV false P n s E = runV true P n s E := by
  intro n
  induction n with
  | zero => intro s E _; rfl
  | succ n ih =>
    intro s E h
    cases s with
    | assign p e => rfl
    | seq s t => exact NoAlias.congr h (ih s E) fun _ => ih t _
    | ite e s t =>
      refine NoAlias.congr h (fun _ => rfl) fun _ h => NoAlias.congr h (fun _ => rfl) fun _ h => ?_
      revert h
      split
      · exact ih s E
      · exact ih t E
    | loop e s =>
      refine NoAlias.congr h (fun _ => rfl) fun _ h => NoAlias.congr h (fun _ => rfl) fun _ h => ?_
      revert h
      split
      · exact fun h => NoAlias.congr h (ih s E) fun _ => ih (.loop e s) _
      · exact fun _ => rfl
    | assert e => rfl
    | call dst f args muts =>
      refine NoAlias.congr h (fun h => ?_) ?_
      · refine NoAlias.congr h (fun _ => rfl) fun _ h => NoAlias.congr h (fun _ => rfl) fun _ h =>
          NoAlias.congr h (fun _ => rfl) fun qs h => NoAlias.congr h (fun _ => rfl) fun _ h => ?_
        cases ha : allApart qs with
        | true => simp
        | false => exact absurd (by simp [ha]) h
      · rintro ⟨d, vs, qs, ws⟩ h
        revert h
        dsimp only
        cases P[f]? with
        | none => exact fun _ => rfl
        | some fd => exact fun h => NoAlias.congr h (ih fd.body _) fun _ _ => rfl

/-- So such a program runs by reference exactly as it does by value, without any check in either. -/
theorem static_same (P : List Fn) (hP : ∀ fd ∈ P, fd.body.static = true) (n : Nat) (s : Stmt) (vs : List Val)
    (hs : s.static = true) : runR false P n s (fresh 0 vs.length) (.node vs) = runV false P n s (.node vs) := by
  have h := static_noAlias P hP n s (.node vs) hs
  rw [unchecked P n s _ h, same_outcome false P n s vs h]

/-! ## Examples -/

/-- `fn bump(x: &mut int, y: &mut int) { x = x + 1; y = y + 1; }` -/
def bump : Fn := ⟨.seq (.assign (.var 0) (.add (.var 0) (.lit 1))) (.assign (.var 1) (.add (.var 1) (.lit 1))), .lit 0⟩

/-- `fn swap(t: int, x: &mut int, y: &mut int) { t = x; x = y; y = t; }`, where `t` is only a local variable. -/
def swap : Fn := ⟨.seq (.assign (.var 0) (.var 1)) (.seq (.assign (.var 1) (.var 2)) (.assign (.var 2) (.var 0))), .lit 0⟩

/-- `fn guarded(x: &mut int, y: &mut int) { y = y + -1; assert x + 1 != 0; }` -/
def guarded : Fn := ⟨.seq (.assign (.var 1) (.add (.var 1) (.lit (-1)))) (.assert (.add (.var 0) (.lit 1))), .lit 0⟩

/-- `f(&mut p, &mut q)`, where variable 1 takes the result. -/
def callOn (f : Nat) (args : List Exp) (p q : Place) : Stmt := .call (.var 1) f args [p, q]

/-- **Overlapping places.** `v = 0; bump(&mut v, &mut v)` leaves 1 in `v` by value and 2 by reference. -/
theorem overlap_differs :
    runV false [bump] 9 (callOn 0 [] (.var 0) (.var 0)) (.node [.int 0, .int 0]) = .ok (.node [.int 1, .int 0]) ∧
    runR false [bump] 9 (callOn 0 [] (.var 0) (.var 0)) (fresh 0 2) (.node [.int 0, .int 0]) = .ok (.node [.int 2, .int 0]) :=
  ⟨rfl, rfl⟩

/-- An assertion that holds by value fails by reference, so a proof about values would be worthless here. -/
theorem overlap_faults :
    runV false [guarded] 9 (callOn 0 [] (.var 0) (.var 0)) (.node [.int 0, .int 0]) = .ok (.node [.int (-1), .int 0]) ∧
    runR false [guarded] 9 (callOn 0 [] (.var 0) (.var 0)) (fresh 0 2) (.node [.int 0, .int 0]) = .error .assert :=
  ⟨rfl, rfl⟩

/-- `swap(&mut a[i], &mut a[j])` with `i = 0` and `j = 2`. The static check can't tell, the one at run time can. -/
example : (callOn 0 [.lit 0] (.at (.var 0) (.var 2)) (.at (.var 0) (.var 3))).static = false ∧
    runR true [swap] 9 (callOn 0 [.lit 0] (.at (.var 0) (.var 2)) (.at (.var 0) (.var 3))) (fresh 0 4)
        (.node [.node [.int 7, .int 8, .int 9], .int 5, .int 0, .int 2])
      = .ok (.node [.node [.int 9, .int 8, .int 7], .int 0, .int 0, .int 2]) :=
  ⟨rfl, rfl⟩

/-- With `i = j` it stops. -/
example : runV true [swap] 9 (callOn 0 [.lit 0] (.at (.var 0) (.var 2)) (.at (.var 0) (.var 3)))
    (.node [.node [.int 7, .int 8, .int 9], .int 5, .int 1, .int 1]) = .error .alias := rfl

/-- Two fields of one struct are apart, and a struct and its field aren't. -/
example : (callOn 0 [] (.at (.var 0) (.lit 0)) (.at (.var 0) (.lit 1))).static = true ∧
    (callOn 0 [] (.var 0) (.at (.var 0) (.lit 1))).static = false := ⟨rfl, rfl⟩

end MutRef

#print axioms MutRef.agree
#print axioms MutRef.same_outcome
#print axioms MutRef.unchecked
#print axioms MutRef.static_same
#print axioms MutRef.overlap_differs
#print axioms MutRef.overlap_faults
