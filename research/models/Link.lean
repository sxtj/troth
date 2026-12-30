import Troth

/-! Why the loop in `formal/Troth/Serve.lean` may skip the check of `requires`, see docs/design/EFFECTS.md. One step only. To
check, in `formal/`: `lake env lean ../research/models/Link.lean`. -/

namespace Troth.Src

/-- `let (t, _) = step(s, a); step(t, b);` with the variables `s a b t x u y`. -/
def linkBody (i : Nat) : Exp :=
  .seq (.assign (.pair (.var 3) (.pair (.var 4) .unit)) (.call i (.pair (.var 0) (.pair (.var 1) .unit)) .unit))
    (.assign (.pair (.var 5) (.pair (.var 6) .unit)) (.call i (.pair (.var 3) (.pair (.var 2) .unit)) .unit))

/-- If the checker accepts a program with such a function, then `step` may be called again after every call. -/
theorem link_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i j : Nat} {f g : Fn} (hf : S[i]? = some f)
    (hg : S[j]? = some g) (hb : g.body = linkBody i) (hl : g.locals.length = 4) {s a b v : Val} {outs : List Val}
    (ha : argsFit [s, a, b] g.params = true) (hr : g.pre [s, a, b]) {n : Nat} (hv : runFn S n i [s, a] = .done v outs)
    (hs : f.pre [s, a]) (hfit : argsFit [s, a] f.params = true) : f.pre [v.nth 0, b] := by
  have hc := source_claims h hg ha hr (n + 1)
  have hq := source_claims h hf hfit hs n
  have hv' : runWith true S n i [s, a] = .done v outs := by rw [hq.2]; exact hv
  obtain ⟨l1, l2, l3, l4, hls⟩ : ∃ l1 l2 l3 l4, g.locals = [l1, l2, l3, l4] := by
    match hm : g.locals, hl with
    | [l1, l2, l3, l4], _ => exact ⟨l1, l2, l3, l4, rfl⟩
  have hj : g.admits true [s, a, b] = true := admits_iff.mpr ⟨ha, hr⟩
  have h1 := hc.1
  simp only [runWith, hg, hj, ite_true, hb, linkBody, Exp.run, Out.andThen, Fn.entry, hls] at h1
  have hu : ∀ env, Place.check env .unit = none := fun _ => rfl
  simp [Env.get, Val.comps, hv', Place.write, Place.read, hu] at h1
  by_cases hp : f.pre [v.nth 0, b]
  · exact hp
  · exfalso
    cases n with
    | zero => simp [runFn, runWith] at hv
    | succ n =>
      have : f.admits true [v.fst, b] = false := by
        have h0 : v.nth 0 = v.fst := by cases v <;> rfl
        rw [h0] at hp
        simpa using fun h => hp (admits_iff.mp h).2
      simp [runWith, hf, this, Out.toEnd, End.only] at h1

#print axioms link_sound
end Troth.Src
