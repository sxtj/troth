import Troth
open Troth

/-- `source_run` of b9f1caf. -/
example : ∀ {S : Src.Prog} {P : Prog}, S.lower = some P → P.ok = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → ∀ n : Nat,
    ∃ g, P[i]? = some g ∧
      match Src.runFn S (n + 1) i args with
      | .done v outs => ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) =
          .done (v.leaves f.ret ++ (Src.tuple outs).leaves (Src.tupleTy f.refs))
      | .fault e => ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .fault e
      | .broken => False
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .run s k σ := by
  intro S P h ok i f hf args ha n
  obtain ⟨g, hg, r⟩ := Src.source_run h ok hf ha n
  refine ⟨g, hg, ?_⟩
  split <;> simp_all [Src.Fn.leaves]

/-- `source_run` of 32037c2, for functions without `&mut` parameters. There, `.done` had only the result. -/
example : ∀ {S : Src.Prog} {P : Prog}, S.lower = some P → P.ok = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.vals = f.params.length →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → ∀ n : Nat,
    ∃ g, P[i]? = some g ∧
      match Src.runFn S (n + 1) i args with
      | .done v outs => outs = [] ∧ v.hasTy f.ret = true ∧
          ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .done (v.leaves f.ret)
      | .fault e => e ≠ .stuck ∧ ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .fault e
      | .broken => False
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .run s k σ := by
  intro S P h ok i f hf hv args ha n
  obtain ⟨g, hg, r⟩ := Src.source_run h ok hf ha n
  refine ⟨g, hg, ?_⟩
  have hr : f.refs = [] := by simp [Src.Fn.refs, hv]
  split
  · next v outs he =>
    rw [he] at r
    obtain ⟨h1, h2, m, h3⟩ := r
    rw [hr] at h2
    have : outs = [] := by cases outs <;> simp_all [Src.argsFit]
    subst this
    exact ⟨rfl, h1, m, by simpa [Src.Fn.leaves, hr, Src.tuple, Src.tupleTy, Src.Val.leaves] using h3⟩
  all_goals simp_all

/-- `source_sound` and the contract of 32037c2, for functions without `&mut` parameters: `ensures` sees the arguments. -/
example {f : Src.Fn} (hv : f.vals = f.params.length) {args : List Src.Val} (ha : args.length = f.params.length) (v : Src.Val) :
    f.post args v [] ↔ f.ens.holds { vars := args, old := args, result := v } := by
  simp [Src.Fn.post, hv, ← ha]

/-- A result is determined by its leaves, as SOUNDNESS.md says of `source_run`. -/
theorem leaves_inj : ∀ {t : Src.Ty} {v w : Src.Val}, v.like t = true → w.like t = true → v.leaves t = w.leaves t → v = w := by
  intro t
  induction t with
  | unit => intro v w hv hw _; cases v <;> cases w <;> simp_all [Src.Val.like]
  | int lo hi => intro v w hv hw h; cases v <;> cases w <;> simp_all [Src.Val.like, Src.Val.leaves]
  | arr lo hi => intro v w hv hw h; cases v <;> cases w <;> simp_all [Src.Val.like, Src.Val.leaves]
  | pair a b iha ihb =>
    intro v w hv hw h
    cases v <;> cases w <;> simp only [Src.Val.like, Bool.and_eq_true, Bool.false_eq_true] at hv hw
    simp only [Src.Val.leaves] at h
    have := List.append_inj h (by rw [Src.Val.width hv.1, Src.Val.width hw.1])
    rw [iha hv.1 hw.1 this.1, ihb hv.2 hw.2 this.2]
  | sum a b iha ihb =>
    intro v w hv hw h
    cases v <;> cases w <;> simp only [Src.Val.like, Bool.false_eq_true] at hv hw <;>
      simp only [Src.Val.leaves, List.cons.injEq, Val.int.injEq] at h
    · rw [iha hv hw (List.append_inj h.2 (by rw [Src.Val.width hv, Src.Val.width hw])).1]
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · rw [ihb hv hw (List.append_inj h.2 rfl).2]

#print axioms leaves_inj
