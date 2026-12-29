import Troth
/-!
What the headline theorems say, written out a second time. `audit.sh` compiles this file, so it fails if a
theorem in `Troth/` starts to say something else. What the words mean is still defined elsewhere: those about source
programs (`Src.runFn`, `Src.Fn.pre`, ...) in `Troth/Source.lean`, and those about core programs (`runN`,
`Form.holds`, ...) in `Troth/Semantics.lean` and `Troth/Typing.lean`.
-/

open Troth

/-! ## Source programs -/

example : ∀ {S : Src.Prog} {n m : Nat}, n ≤ m → ∀ (i : Nat) (args : List Src.Val),
    Src.runFn S n i args = .timeout ∨ Src.runFn S m i args = Src.runFn S n i args :=
  @Troth.Src.runFn_mono

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → f.pre args → ∀ n : Nat,
    match Src.runFn S n i args with
    | .done v => v.hasTy f.ret = true ∧ f.post args v
    | .fault _ => False
    | .timeout => True :=
  @Troth.Src.source_sound

example : ∀ {S : Src.Prog} {cs : List Cert}, S.check cs = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    f.dec.isSome = true → ∀ {args : List Src.Val}, Src.argsFit args f.params = true → f.pre args →
    ∃ n v, Src.runFn S n i args = .done v ∧ v.hasTy f.ret = true ∧ f.post args v :=
  @Troth.Src.source_total

example : ∀ {S : Src.Prog} {P : Prog}, S.lower = some P → P.ok = true → ∀ {i : Nat} {f : Src.Fn}, S[i]? = some f →
    ∀ {args : List Src.Val}, Src.argsFit args f.params = true → ∀ n : Nat,
    ∃ g, P[i]? = some g ∧
      match Src.runFn S (n + 1) i args with
      | .done v => ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .done (v.leaves f.ret)
      | .fault e => ∃ m, runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .fault e
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start ((Src.tuple args).leaves (Src.tupleTy f.params))) = .run s k σ :=
  @Troth.Src.source_run

/-! ## Core programs -/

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
