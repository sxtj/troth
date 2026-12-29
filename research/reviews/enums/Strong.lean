import Troth
/-! What `source_run` leaves out: the shape and the type of the result, without which two results may have the same leaves.
For commit `558b6c4`. `source_run` has said it since. -/
namespace Troth.Src

/-- `source_run` also says this of ill-typed results: here `v` has the leaves of `.inl .unit`. -/
example : (Val.int 0).leaves (.sum .unit .unit) = (Val.inl .unit).leaves (.sum .unit .unit) := by decide

/-- Between values of the type, the leaves decide. -/
theorem leaves_inj {v : Val} : ∀ {w : Val} {t : Ty}, v.like t = true → w.like t = true → v.leaves t = w.leaves t → v = w := by
  induction v with
  | unit | int | arr => intro w t hv hw h; cases t <;> cases w <;> simp_all [Val.like, Val.leaves]
  | pair a b iha ihb =>
    intro w t hv hw h
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at hv
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hw
    simp only [Val.leaves] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [Val.width hv.1, Val.width hx])
    rw [iha hv.1 hx h1, ihb hv.2 hy h2]
  | inl a ih =>
    intro w t hv hw h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at hv
    rcases Val.like_sum hw with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ <;> simp only [Val.leaves, List.cons.injEq] at h
    · rw [ih hv hx (List.append_inj h.2 (by rw [Val.width hv, Val.width hx])).1]
    · simp at h
  | inr a ih =>
    intro w t hv hw h
    cases t <;> simp only [Val.like, Bool.false_eq_true] at hv
    rcases Val.like_sum hw with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ <;> simp only [Val.leaves, List.cons.injEq] at h
    · simp at h
    · rw [ih hv hx (List.append_inj h.2 rfl).2]

/-- The stronger statement holds: the result has the type, also in programs that nobody verified. -/
theorem source_run_typed {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) {i : Nat} {f : Fn}
    (hf : S[i]? = some f) {args : List Val} (ha : argsFit args f.params = true) (n : Nat) {v : Val}
    (hv : runFn S n i args = .done v) : v.hasTy f.ret = true := by
  cases n with
  | zero => simp [runFn] at hv
  | succ n =>
    obtain ⟨g, hg, hm, L, hok⟩ := Prog.lower_get h ok hf
    have r := Fn.lower_run (calls_ok h ok n) L hok (argsFit_like ha) .stop
    have fit := argsFit_leaves (Fn.params_fine L hok) ha
    have fin : ∀ {w : Val}, w.like f.ret = true →
        Reaches P (.run g.body .stop (g.entry ((tuple args).leaves (tupleTy f.params)))) (unwind (w.leaves f.ret) .stop) →
        w.hasTy f.ret = true := by
      rintro w hw ⟨m, hm'⟩
      have := type_safety ok hm (vs := (tuple args).leaves (tupleTy f.params)) (by rw [L.params.2]; exact fit) m
      rw [Troth.Fn.start, hm'] at this
      simp only [unwind] at this
      rw [L.rets.2] at this
      exact leaves_hasTy hw this
    rw [comps_tuple] at r
    simp only [runFn, hf] at hv
    cases ho : f.body.run (runFn S n) n (f.entry args) <;> rw [ho] at r hv <;> simp only [End.done.injEq, reduceCtorEq] at hv
    · subst hv; exact fin r.1 r.2
    · subst hv; exact fin r.1 r.2

/-- No stuck runs either. -/
theorem source_not_stuck {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) {i : Nat} {f : Fn}
    (hf : S[i]? = some f) {args : List Val} (ha : argsFit args f.params = true) (n : Nat) :
    runFn S n i args ≠ .fault .stuck := by
  intro hv
  cases n with
  | zero => simp [runFn] at hv
  | succ n =>
    obtain ⟨g, hg, h'⟩ := source_run h ok hf ha n
    obtain ⟨g', hg', hm, L, hok⟩ := Prog.lower_get h ok hf
    rw [hg] at hg'; cases hg'
    rw [hv] at h'
    obtain ⟨m, hm'⟩ := h'
    have := type_safety ok hm (vs := (tuple args).leaves (tupleTy f.params)) (by rw [L.params.2]; exact argsFit_leaves (Fn.params_fine L hok) ha) m
    rw [hm'] at this
    exact this rfl

#print axioms source_run_typed
#print axioms leaves_inj
end Troth.Src
