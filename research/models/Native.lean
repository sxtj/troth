import Troth

/-! What a proved emitter would give, see docs/design/NATIVE_CODE.md. `Emits` is an assumption: there is no emitter.
To check, in `formal/`: `lake env lean ../research/models/Native.lean`. Compiles at commit `8bedcd4`,
before `&mut` parameters gave runs final values. -/

open Troth
namespace Scratch

/-- How a native program ends. -/
inductive Exit where
  | done (rs : List Val)
  | fault (e : Fault)
  /-- Out of memory or stack. -/
  | resource

/-- Machine code and what it does. `none`: still running after that many steps. -/
structure Machine where
  Code : Type
  run : Code → Nat → List Val → Nat → Option Exit

/-- What an emitter from core would have to satisfy. Every native run that ends did what core does, or ran out of
resources, and if core ends then so does the native run. -/
def Emits (M : Machine) (P : Prog) (c : M.Code) : Prop :=
  ∀ i g vs, P[i]? = some g → valsFit vs (tys g.params) = true →
    (∀ m o, M.run c i vs m = some o →
      match o with
      | .done rs => ∃ n, runN P n (g.start vs) = .done rs
      | .fault e => ∃ n, runN P n (g.start vs) = .fault e
      | .resource => True) ∧
    ((∀ n, ∃ s k σ, runN P n (g.start vs) = .run s k σ) ∨ ∃ m o, M.run c i vs m = some o)

theorem run_unique {P : Prog} {c : Config} {n m : Nat} {rs : List Val} (h : runN P n c = .done rs) :
    runN P m c = .done rs ∨ ∃ s k σ, runN P m c = .run s k σ ∧ m ≤ n := by
  rcases Nat.le_total n m with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact .inl (by rw [runN_add, h, Src.runN_done])
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [runN_add] at h
    cases hc : runN P m c with
    | run s k σ => exact .inr ⟨s, k, σ, rfl, hm⟩
    | done rs' => rw [hc, Src.runN_done] at h; exact .inl h
    | fault e => rw [hc, Src.runN_fault] at h; simp at h

/-- **From the source contract to native code**, given `Emits`. -/
theorem native_sound {M : Machine} {S : Src.Prog} {cs : List Cert} {P : Prog} {c : M.Code} (h : S.check cs = true)
    (hl : S.lower = some P) (hP : P.ok = true) (hc : Emits M P c) {i : Nat} {f : Src.Fn} (hf : S[i]? = some f)
    {args : List Src.Val} (ha : Src.argsFit args f.params = true) (hreq : f.pre args)
    (hv : ∀ g, P[i]? = some g → valsFit ((Src.tuple args).leaves (Src.tupleTy f.params)) (tys g.params) = true)
    {m : Nat} {o : Exit} (hr : M.run c i ((Src.tuple args).leaves (Src.tupleTy f.params)) m = some o) :
    match o with
    | .done rs => ∃ v, rs = v.leaves f.ret ∧ v.hasTy f.ret = true ∧ f.post args v
    | .fault _ => False
    | .resource => True := by
  obtain ⟨g, hg, -⟩ := Src.source_run hl hP hf ha 0
  have he := (hc i g _ hg (hv g hg)).1 m o hr
  cases o with
  | resource => trivial
  | done rs =>
    obtain ⟨n, hn⟩ := he
    obtain ⟨g', hg', hs⟩ := Src.source_run hl hP hf ha (n + 1)
    obtain rfl : g = g' := by rw [hg] at hg'; exact Option.some.inj hg'
    have hsound := Src.source_sound h hf ha hreq (n + 1 + 1)
    cases hx : Src.runFn S (n + 1 + 1) i args with
    | done v =>
      rw [hx] at hs hsound
      obtain ⟨-, k, hk⟩ := hs
      rcases run_unique (m := n) hk with h1 | ⟨_, _, _, h1, -⟩
      · rw [hn] at h1; exact ⟨v, by simpa using h1, hsound.1, hsound.2⟩
      · rw [hn] at h1; simp at h1
    | fault e => rw [hx] at hsound; exact hsound.elim
    | broken => rw [hx] at hsound; exact hsound.elim
    | timeout =>
      rw [hx] at hs
      obtain ⟨k, s, κ, σ, hk, hk'⟩ := hs
      rcases run_unique (m := k) hn with h1 | ⟨_, _, _, _, h2⟩
      · rw [hk'] at h1; simp at h1
      · omega
  | fault e =>
    obtain ⟨n, hn⟩ := he
    obtain ⟨g', hg', hs⟩ := Src.source_run hl hP hf ha (n + 1)
    obtain rfl : g = g' := by rw [hg] at hg'; exact Option.some.inj hg'
    have hsound := Src.source_sound h hf ha hreq (n + 1 + 1)
    have hstable : ∀ j, n ≤ j → runN P j (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .fault e := by
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
      rw [runN_add, hn, Src.runN_fault]
    cases hx : Src.runFn S (n + 1 + 1) i args with
    | done v =>
      rw [hx] at hs
      obtain ⟨-, k, hk⟩ := hs
      rcases run_unique (m := n + k) hk with h1 | ⟨_, _, _, h1, -⟩ <;> rw [hstable _ (by omega)] at h1 <;> simp at h1
    | fault e => rw [hx] at hsound; exact hsound.elim
    | broken => rw [hx] at hsound; exact hsound.elim
    | timeout =>
      rw [hx] at hs
      obtain ⟨k, s, κ, σ, hk, hk'⟩ := hs
      rw [hstable _ (by omega)] at hk'; simp at hk'

#print axioms native_sound
end Scratch
