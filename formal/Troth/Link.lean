import Troth.Serve

/-!
# When a loop never has to look at `requires`

A native program can't evaluate `requires`. `troth build` adds two functions to a program that runs in a loop, and has the checker
accept it with them. `linked_enough` says that the loop then never refuses a call. The program that runs doesn't have the two
functions. They come last and nobody calls them, so all others do the same, but that isn't proved.
-/

namespace Troth.Src

/-- Calls `f`, which is function `j`, in the state that function `i` returns, with any input. `linked` in `step.rs` makes the same. -/
def startStep (i j : Nat) (f : Fn) : Fn :=
  { name := "start_step", params := [.arr 0 255], vals := 1, locals := [], ret := f.ret, req := .lit 1, ens := .lit 1, dec := none,
    body := .call j (.pair (.call i .unit .unit) (.pair (.var 0) .unit)) .unit }

/-- Calls `f`, which is function `j`, twice, with any two inputs, if the first call is allowed. -/
def stepStep (j : Nat) (f : Fn) (t : Ty) : Fn :=
  { name := "step_step", params := [t, .arr 0 255, .arr 0 255], vals := 3, locals := [f.ret], ret := f.ret, req := f.req, ens := .lit 1,
    dec := none, body := .seq (.assign (.var 3) (.call j (.pair (.var 0) (.pair (.var 1) .unit)) .unit))
      (.call j (.pair (.fst (.var 3)) (.pair (.var 2) .unit)) .unit) }

/-- Only names the variables below `n`. The lowering refuses other ones. -/
def Spec.within (n : Nat) : Spec → Bool
  | .var x | .old x => x < n
  | .unit | .lit _ | .result | .bound _ | .arg _ => true
  | .fst a | .snd a | .inl a | .inr a | .len a | .not a | .app _ a => a.within n
  | .pair a b | .bin _ a b | .idx a b | .row _ a b | .cmp _ a b | .same a b | .perm a b | .and a b | .or a b | .imp a b => a.within n && b.within n
  | .case a b c | .ite a b c | .all a b c => a.within n && b.within n && c.within n

theorem Spec.within_eval {n : Nat} {p : Spec} : ∀ {V W : View}, p.within n = true → (∀ x, x < n → V.vars.get x = W.vars.get x) →
    (∀ x, x < n → V.old.get x = W.old.get x) → V.result = W.result → V.bound = W.bound → V.args = W.args → p.eval V = p.eval W := by
  induction p with
  | var x => intro V W h hv _ _ _ _; exact hv x (by simpa [within] using h)
  | old x => intro V W h _ ho _ _ _; exact ho x (by simpa [within] using h)
  | case a p q iha ihp ihq =>
    intro V W h hv ho hr hb hs
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, iha h.1.1 hv ho hr hb hs]
    split
    · exact ihp h.1.2 hv ho hr hb (by simp [hs])
    · exact ihq h.2 hv ho hr hb (by simp [hs])
    · rfl
  | all lo hi p iha ihb ihp =>
    intro V W h hv ho hr hb hs
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, iha h.1.1 hv ho hr hb hs, ihb h.1.2 hv ho hr hb hs]
    congr 2
    funext k
    rw [ihp (V := { V with bound := k :: V.bound }) (W := { W with bound := k :: W.bound }) h.2 hv ho hr (by simp [hb]) hs]
  | fst a ih | snd a ih | inl a ih | inr a ih | len a ih | not a ih | app _ a _ ih =>
    intro V W h hv ho hr hb hs
    simp only [within] at h
    simp only [eval, ih h hv ho hr hb hs]
  | pair a b iha ihb | bin _ a b iha ihb | idx a b iha ihb | row _ a b iha ihb | cmp _ a b iha ihb | same a b iha ihb
  | perm a b iha ihb | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    intro V W h hv ho hr hb hs
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, iha h.1 hv ho hr hb hs, ihb h.2 hv ho hr hb hs]
  | ite a b c iha ihb ihc =>
    intro V W h hv ho hr hb hs
    simp only [within, Bool.and_eq_true] at h
    simp only [eval, iha h.1.1 hv ho hr hb hs, ihb h.1.2 hv ho hr hb hs, ihc h.2 hv ho hr hb hs]
  | _ => intro V W h hv ho hr hb hs; simp_all [eval]

/-- **If the checker accepts the program with both functions, no call of a native loop needs `requires` to be checked.** -/
theorem linked_enough {S : Prog} {cs : List Cert} (h : S.check cs = true) {i j k l : Nat} {g f : Fn} {t : Ty}
    (hj : S[j]? = some f) (hk : S[k]? = some (startStep i j f)) (hl : S[l]? = some (stepStep j f t))
    (hi : S[i]? = some g) (hp : f.params = [t, .arr 0 255]) (hr : f.req.within 2 = true)
    {n : Nat} {s : Val} (hs : runFn S n i [] = .done s []) (m : Nat) (xs : List Val) (hx : ∀ x ∈ xs, x.hasTy (.arr 0 255) = true) :
    (serve S j f m s xs).2 ≠ .refused := by
  have one : ∀ (a : List Val), Spec.holds (.lit 1) { vars := a, old := a } := by simp [Spec.holds, Spec.eval, Val.truth, Val.toInt]
  have grow : ∀ {n m : Nat} {i : Nat} {a : List Val} {v : Val} {o : List Val}, n ≤ m → runFn S n i a = .done v o → runFn S m i a = .done v o :=
    fun hm e => by rcases runFn_mono (S := S) hm _ _ with q | q <;> rw [e] at q <;> first | cases q | exact q
  refine never_refused ?_ xs hx s ?_
  · intro s x t' y hc hd z hz
    obtain ⟨h1, h2⟩ := admits_iff.mp hc
    have hd' := grow (Nat.le_succ m) hd
    have same := (source_claims h hj h1 h2 (m + 1)).2
    rw [hp] at h1
    simp only [argsFit, Bool.and_eq_true, Bool.and_true] at h1
    have bad := (source_claims h hl (args := [s, x, z]) (by simp [stepStep, argsFit, h1.1, h1.2, hz])
      (by
        unfold Fn.pre Spec.holds at h2 ⊢
        rw [← h2]
        refine congrArg (Val.truth · ) (Spec.within_eval (p := f.req) hr ?_ ?_ rfl rfl rfl) <;>
          · intro v hv
            match v, hv with
            | 0, _ => rfl
            | 1, _ => rfl) (m + 2)).1
    rw [runWith] at bad
    simp only [hl] at bad
    split at bad
    · refine Decidable.byContradiction fun hn => ?_
      apply bad
      simp only [stepStep, Fn.entry, Exp.run, Out.andThen, Env.get, List.getD, List.cons_append, List.nil_append, List.map, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, Place.check, Place.parts, apart, List.all_nil, clashes, List.any_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        Place.read, Val.comps, List.append_nil, same, hd', Place.write, List.set, Val.fst]
      rw [runWith]
      simp only [hj, hn, ite_false, Out.toEnd, End.only]
    · exact absurd rfl bad
  · intro z hz
    have hs' := grow (Nat.le_succ n) hs
    have bad := (source_claims h hk (args := [z]) (by simp [startStep, argsFit, hz]) (one _) (n + 2)).1
    -- `start` was called in an audited run, so its own contract was fine.
    have fine : g.admits true [] = true := by
      refine Decidable.byContradiction fun hn => ?_
      apply bad
      rw [runWith]
      simp only [hk]
      split
      · simp only [startStep, Fn.entry, Exp.run, Out.andThen, Place.check, Place.parts, apart, List.all_nil, clashes, List.any_nil, Bool.not_true,
          Bool.false_eq_true, ite_false, Place.read, Val.comps, List.append_nil]
        rw [runWith]
        simp only [hi, hn, ite_false, Out.toEnd, End.only, Bool.false_eq_true]
      · rfl
    obtain ⟨h1, h2⟩ := admits_iff.mp fine
    have same := (source_claims h hi h1 h2 (n + 1)).2
    rw [runWith] at bad
    simp only [hk] at bad
    split at bad
    · refine Decidable.byContradiction fun hn => ?_
      apply bad
      simp only [startStep, Fn.entry, Exp.run, Out.andThen, Env.get, List.getD, List.map, List.getElem?_cons_zero,
        Option.getD_some, Place.check, Place.parts, apart, List.all_nil, clashes, List.any_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        Place.read, Val.comps, List.append_nil, same, hs', Place.write]
      rw [runWith]
      simp only [hj, hn, ite_false, Out.toEnd, End.only]
    · exact absurd rfl bad

end Troth.Src
