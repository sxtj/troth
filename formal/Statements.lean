import Troth
/-!
What the headline theorems say, written out a second time. `audit.sh` compiles this file, so it fails if a
theorem in `Troth/` starts to say something else. What the words mean (`runN`, `Form.holds`, ...) is still
defined in `Troth/Semantics.lean` and `Troth/Typing.lean`.
-/

open Troth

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
