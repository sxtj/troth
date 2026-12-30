import Troth.Serve

/-!
What the review of the loop proved about it. Nothing depends on this file.

    cd formal && lake env lean ../research/reviews/serve/Loop.lean      # prints the axioms
-/

set_option linter.unusedSimpArgs false

namespace Troth.Src

/-- The conclusions of `serve_sound` and `serve_total` hold for a loop that refuses everything. -/
def never : List Val → List Val × Stop | [] => ([], .finished) | _ => ([], .refused)

theorem never_sound (f : Fn) (s : Val) (xs : List Val) :
    Allowed f s xs (never xs).1 ∧
      match (never xs).2 with
      | .finished => (never xs).1.length = xs.length
      | .refused => True
      | .timeout => True
      | .failed _ => False := by
  cases xs <;> exact ⟨.nil, by simp [never]⟩

theorem never_total (xs : List Val) : (never xs).2 ≠ .timeout := by cases xs <;> simp [never]

/-- What really happens, with the states that `runFn` returns. -/
inductive Ran (S : Prog) (i : Nat) (f : Fn) (n : Nat) : Val → List Val → List Val → Val → Prop where
  | nil {s} : Ran S i f n s [] [] s
  | step {s x t y xs ys u} : argsFit [s, x] f.params = true → f.pre [s, x] →
      runFn S n i [s, x] = .done (.pair t (.pair y .unit)) [] → Ran S i f n t xs ys u → Ran S i f n s (x :: xs) (y :: ys) u

/-- `serve` is that: the outputs are those of the calls in this order, each from the state before, and it stops as `refused` only
in front of an input that the types or `requires` refuse in the state that was reached. -/
theorem serve_exact {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hs : f.stepShape = true) (n : Nat) (s : Val) (xs : List Val) :
    ∃ done rest u, xs = done ++ rest ∧ Ran S i f n s done (serve S i f n s xs).1 u ∧
      match (serve S i f n s xs).2 with
      | .finished => rest = []
      | .refused => ∃ x r, rest = x :: r ∧ ¬ (argsFit [u, x] f.params = true ∧ f.pre [u, x])
      | .timeout => ∃ x r, rest = x :: r ∧ runFn S n i [u, x] = .timeout
      | .failed _ => False := by
  induction xs generalizing s with
  | nil => exact ⟨[], [], s, rfl, .nil, rfl⟩
  | cons x xs ih =>
    by_cases hc : f.admits true [s, x] = true
    · obtain ⟨h1, h2⟩ := admits_iff.mp hc
      have r := source_sound h hf h1 h2 n
      cases hr : runFn S n i [s, x] with
      | done v outs =>
        rw [hr] at r
        obtain ⟨t, y, rfl, rfl⟩ := Fn.stepShape_result hs r.1 r.2.1
        obtain ⟨d, rest, u, e, a, b⟩ := ih t
        have ho : serveOne S i f n s x = .ok (t, y) := by simp only [serveOne, hc, ite_true, hr]
        refine ⟨x :: d, rest, u, by simp [e], ?_, ?_⟩
        · simp only [serve, ho]; exact .step h1 h2 hr a
        · simp only [serve, ho]; exact b
      | fault e | broken => rw [hr] at r; exact r.elim
      | timeout =>
        have ho : serveOne S i f n s x = .error .timeout := by simp only [serveOne, hc, ite_true, hr]
        exact ⟨[], x :: xs, s, rfl, by simp only [serve, ho]; exact .nil, by simp only [serve, ho]; exact ⟨x, xs, rfl, hr⟩⟩
    · have ho : serveOne S i f n s x = .error .refused := by simp [serveOne, hc]
      exact ⟨[], x :: xs, s, rfl, by simp only [serve, ho]; exact .nil,
        by simp only [serve, ho]; exact ⟨x, xs, rfl, fun hh => hc (admits_iff.mpr hh)⟩⟩

/-- If every state that `start` or `step` can return is allowed with any input, no call is refused. -/
theorem never_refused {S : Prog} {i : Nat} {f : Fn} {n : Nat}
    (next : ∀ s x t y, f.admits true [s, x] = true → runFn S n i [s, x] = .done (.pair t (.pair y .unit)) [] →
      ∀ z, z.hasTy (.arr 0 255) = true → f.admits true [t, z] = true)
    (xs : List Val) (hx : ∀ x ∈ xs, x.hasTy (.arr 0 255) = true)
    (s : Val) (first : ∀ z, z.hasTy (.arr 0 255) = true → f.admits true [s, z] = true) :
    (serve S i f n s xs).2 ≠ .refused := by
  induction xs generalizing s with
  | nil => simp [serve]
  | cons x xs ih =>
    have hc := first x (hx x (by simp))
    cases ho : serveOne S i f n s x with
    | ok p =>
      obtain ⟨t, y⟩ := p
      have hr : runFn S n i [s, x] = .done (.pair t (.pair y .unit)) [] := by
        simp only [serveOne, hc, ite_true] at ho
        split at ho <;> simp_all
      simp only [serve, ho]
      exact ih (fun z hz => hx z (by simp [hz])) t (next s x t y hc hr)
    | error e =>
      simp only [serve, ho]
      rintro rfl
      simp only [serveOne, hc, ite_true] at ho
      split at ho <;> simp_all

/-! ## The two functions that `troth build` adds are enough -/

/-- As `linked` in `step.rs` makes them. -/
def startStep (i j : Nat) (f : Fn) : Fn :=
  { name := "start_step", params := [.arr 0 255], vals := 1, locals := [], ret := f.ret, req := .lit 1, ens := .lit 1, dec := none,
    body := .call j (.pair (.call i .unit .unit) (.pair (.var 0) .unit)) .unit }
def stepStep (j : Nat) (f : Fn) (t : Ty) : Fn :=
  { name := "step_step", params := [t, .arr 0 255, .arr 0 255], vals := 3, locals := [f.ret], ret := f.ret, req := f.req, ens := .lit 1,
    dec := none, body := .seq (.assign (.var 3) (.call j (.pair (.var 0) (.pair (.var 1) .unit)) .unit))
      (.call j (.pair (.fst (.var 3)) (.pair (.var 2) .unit)) .unit) }

/-- Only names the variables below `n`. The lowering refuses other ones. -/
def Spec.within (n : Nat) : Spec → Bool
  | .var x | .old x => x < n
  | .unit | .lit _ | .result | .bound _ | .arg _ => true
  | .fst a | .snd a | .inl a | .inr a | .len a | .not a | .app _ a => a.within n
  | .pair a b | .bin _ a b | .idx a b | .cmp _ a b | .same a b | .perm a b | .and a b | .or a b | .imp a b => a.within n && b.within n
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
  | pair a b iha ihb | bin _ a b iha ihb | idx a b iha ihb | cmp _ a b iha ihb | same a b iha ihb | perm a b iha ihb | and a b iha ihb
  | or a b iha ihb | imp a b iha ihb =>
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
        Place.read, Val.comps, List.append_nil, same, hd', Place.write, tuple, List.set, Val.fst]
      rw [runWith]
      simp only [hj, hn, ite_false, Out.toEnd, End.only, Bool.false_eq_true]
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
      simp only [startStep, Fn.entry, Exp.run, Out.andThen, Env.get, List.getD, List.cons_append, List.nil_append, List.map, List.getElem?_cons_zero,
        Option.getD_some, Place.check, Place.parts, apart, List.all_nil, clashes, List.any_nil, Bool.not_true, Bool.false_eq_true, ite_false,
        Place.read, Val.comps, List.append_nil, same, hs', Place.write, tuple]
      rw [runWith]
      simp only [hj, hn, ite_false, Out.toEnd, End.only, Bool.false_eq_true]
    · exact absurd rfl bad

end Troth.Src

#print axioms Troth.Src.never_sound
#print axioms Troth.Src.never_total
#print axioms Troth.Src.serve_exact
#print axioms Troth.Src.never_refused
#print axioms Troth.Src.linked_enough
