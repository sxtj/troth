import Troth.Typing

/-!
# Troth Core: weakest preconditions and their soundness

`wp` is a semantic (shallow) weakest precondition for partial correctness, in which a loop is
cut at its invariant and a call is replaced by its contract. `wp_safe` says that if every
function's body meets its contract according to `wp`, then no run faults and every result
satisfies `ens`.
-/

namespace Troth

/-- Variables that a statement can assign. -/
def Stmt.mods : Stmt → List Var
  | .assign _ x _ | .assignB _ x _ | .store _ x _ _ | .fill _ x _ _ => [x]
  | .seq s t | .ite _ _ s t => s.mods ++ t.mods
  | .while _ _ _ _ s => s.mods
  | .call _ xs _ _ => xs
  | .skip | .assert _ _ | .prove _ _ | .ret _ _ => []

/-- `σ` and `σ'` agree on every variable that is not in `M`. -/
def Store.agree (M : List Var) (σ σ' : Store) : Prop := ∀ x, x ∉ M → σ'.get x = σ.get x

/-- `rs` meets the postcondition of `f`, called with arguments `vs`. -/
def Fn.post (f : Fn) (vs rs : List Val) : Prop :=
  f.ens.holds ((f.entry vs).setMany (names f.rets) rs)

/-- The value of a measure in a store. -/
def Term.measure (t : Term) (σ : Store) : Int := (t.eval σ.get []).toInt

/-- Rank and measure of the running call, if its function claims to return. -/
abbrev Claim := Option (Nat × Int)

def Fn.claim (f : Fn) (vs : List Val) : Claim := f.dec.map fun d => (d.1, d.2.measure (f.entry vs))

/-- A call that claims `c'` is allowed in a run that claims `c`. -/
def Claim.allows (c c' : Claim) : Prop :=
  ∀ r m, c = some (r, m) → ∃ r' m', c' = some (r', m') ∧ (r' < r ∨ r' = r ∧ 0 ≤ m ∧ m' < m)

/-- One iteration from `σ` to `σ'` makes progress. -/
def progress (dec : Option Term) (σ σ' : Store) : Prop :=
  ∀ t, dec = some t → 0 ≤ t.measure σ ∧ t.measure σ' < t.measure σ

/-- `R` is what `ret` must establish and `Q` what falling through must establish. If `C` is a claim,
the statement also has to finish. -/
def wp (P : Prog) (Γ : TyEnv) (C : Claim) : Stmt → (List Val → Prop) → (Store → Prop) → Store → Prop
  | .skip, _, Q, σ => Q σ
  | .assign _ x e, _, Q, σ => ∃ v, e.eval σ = .ok v ∧ Q (σ.set x v)
  | .assignB _ x b, _, Q, σ => ∃ v, b.eval σ = .ok v ∧ Q (σ.set x (.int (if v then 1 else 0)))
  | .store _ a i e, _, Q, σ =>
    ∃ n v xs, i.eval σ = .ok (.int n) ∧ e.eval σ = .ok (.int v) ∧ σ.get a = .arr xs ∧
      inBounds xs n = true ∧ Q (σ.set a (.arr (setI xs n v)))
  | .fill _ a e i, _, Q, σ =>
    ∃ v n, e.eval σ = .ok (.int v) ∧ i.eval σ = .ok (.int n) ∧
      Q (σ.set a (.arr (List.replicate n.toNat v)))
  | .seq s t, R, Q, σ => wp P Γ C s R (wp P Γ C t R Q) σ
  | .ite _ b s t, R, Q, σ =>
    ∃ v, b.eval σ = .ok v ∧ (v = true → wp P Γ C s R Q σ) ∧ (v = false → wp P Γ C t R Q σ)
  | .while _ b inv dec s, R, Q, σ =>
    inv.holds σ ∧ (C.isSome → dec.isSome) ∧ ∀ σ', σ'.wt Γ → σ.agree s.mods σ' → inv.holds σ' →
      ∃ v, b.eval σ' = .ok v ∧ (v = true → wp P Γ C s R (fun σ'' => inv.holds σ'' ∧ progress dec σ' σ'') σ') ∧
        (v = false → Q σ')
  | .assert _ b, _, Q, σ => b.eval σ = .ok true ∧ Q σ
  | .prove _ p, _, Q, σ => p.holds σ ∧ Q σ
  | .call _ xs f args, _, Q, σ =>
    ∃ vs fd, evalArgs σ args = .ok vs ∧ P[f]? = some fd ∧ fd.req.holds (fd.entry vs) ∧
      C.allows (fd.claim vs) ∧ ∀ rs, valsFit rs (tys fd.rets) = true → fd.post vs rs → Q (σ.setMany xs rs)
  | .ret _ es, R, _, σ => ∃ vs, evalArgs σ es = .ok vs ∧ R vs

theorem wp_mono {P : Prog} {Γ : TyEnv} {C : Claim} {R : List Val → Prop} :
    ∀ (s : Stmt) {Q Q' : Store → Prop} {σ : Store}, (∀ σ, Q σ → Q' σ) →
      wp P Γ C s R Q σ → wp P Γ C s R Q' σ := by
  intro s
  induction s with
  | skip => intro Q Q' σ h hw; exact h _ hw
  | assign l x e => intro Q Q' σ h ⟨v, hv, hq⟩; exact ⟨v, hv, h _ hq⟩
  | assignB l x b => intro Q Q' σ h ⟨v, hv, hq⟩; exact ⟨v, hv, h _ hq⟩
  | fill l a e i =>
    intro Q Q' σ h ⟨v, n, h1, h2, hq⟩; exact ⟨v, n, h1, h2, h _ hq⟩
  | store l a i e =>
    intro Q Q' σ h ⟨n, v, xs, h1, h2, h3, h4, hq⟩; exact ⟨n, v, xs, h1, h2, h3, h4, h _ hq⟩
  | seq s t ihs iht => intro Q Q' σ h hw; exact ihs (fun _ => iht h) hw
  | ite l b s t ihs iht =>
    intro Q Q' σ h ⟨v, hv, h1, h2⟩; exact ⟨v, hv, fun e => ihs h (h1 e), fun e => iht h (h2 e)⟩
  | «while» l b inv dec s _ =>
    intro Q Q' σ h ⟨hi, hd, hw⟩
    refine ⟨hi, hd, fun σ' ht ha hi' => ?_⟩
    obtain ⟨v, hv, h1, h2⟩ := hw σ' ht ha hi'
    exact ⟨v, hv, h1, fun e => h _ (h2 e)⟩
  | assert l b => intro Q Q' σ h ⟨hb, hq⟩; exact ⟨hb, h _ hq⟩
  | prove l p => intro Q Q' σ h ⟨hp, hq⟩; exact ⟨hp, h _ hq⟩
  | call l xs f args =>
    intro Q Q' σ h ⟨vs, fd, h1, h2, h3, h4, hq⟩
    exact ⟨vs, fd, h1, h2, h3, h4, fun rs hr hp => h _ (hq rs hr hp)⟩
  | ret l es => intro Q Q' σ _ hw; exact hw

theorem agree_set {M : List Var} {σ : Store} {x : Var} {v : Val} (h : x ∈ M) :
    σ.agree M (σ.set x v) := by
  intro y hy
  rw [Store.get_set, ite_eq_right]
  intro e; subst e; exact hy h

/-- Falling through also establishes that the store is well typed and that only `s.mods`
changed. -/
theorem wp_frame {P : Prog} {Γ : TyEnv} {C : Claim} {T : List Ty} {R : List Val → Prop} :
    ∀ (s : Stmt) {Q : Store → Prop} {σ : Store}, s.ok P Γ T = true → σ.wt Γ →
      wp P Γ C s R Q σ → wp P Γ C s R (fun σ' => Q σ' ∧ σ'.wt Γ ∧ σ.agree s.mods σ') σ := by
  intro s
  induction s with
  | skip => intro Q σ _ hσ hw; exact ⟨hw, hσ, fun _ _ => rfl⟩
  | assign l x e =>
    intro Q σ hs hσ ⟨v, hv, hq⟩
    refine ⟨v, hv, hq, ?_, agree_set (by simp [Stmt.mods])⟩
    simp only [Stmt.ok] at hs
    split at hs
    · next t ht =>
      refine Store.wt_set hσ (fun u hu => ?_)
      rw [ht] at hu
      cases hu
      rcases AExp.eval_fits hσ hs with ⟨w, hw, tw⟩ | ⟨f, hf, _⟩
      · rw [hv] at hw; cases hw; exact tw
      · rw [hv] at hf; cases hf
    · simp at hs
  | assignB l x b =>
    intro Q σ hs hσ ⟨v, hv, hq⟩
    refine ⟨v, hv, hq, ?_, agree_set (by simp [Stmt.mods])⟩
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    refine Store.wt_set hσ (fun u hu => ?_)
    have h1 := hs.2
    rw [hu] at h1
    exact Ty.sub_sound h1 (by cases v <;> simp [Val.hasTy, inRange])
  | fill l a e i =>
    intro Q σ hs hσ ⟨v, n, h1, h2, hq⟩
    refine ⟨v, n, h1, h2, hq, ?_, agree_set (by simp [Stmt.mods])⟩
    simp only [Stmt.ok] at hs
    split at hs
    · next lo hi ha =>
      simp only [Bool.and_eq_true] at hs
      refine Store.wt_set hσ (fun u hu => ?_)
      rw [ha] at hu
      cases hu
      rcases AExp.eval_fits hσ hs.1 with ⟨v', hv', tv⟩ | ⟨f, hf, _⟩
      · rcases AExp.eval_fits hσ hs.2 with ⟨n', hn', tn⟩ | ⟨f, hf, _⟩
        · rw [h1] at hv'; cases hv'
          rw [h2] at hn'; cases hn'
          exact replicate_hasTy tn tv
        · rw [h2] at hf; cases hf
      · rw [h1] at hf; cases hf
    · simp at hs
  | store l a i e =>
    intro Q σ hs hσ ⟨n, v, xs, h1, h2, h3, h4, hq⟩
    refine ⟨n, v, xs, h1, h2, h3, h4, hq, ?_, agree_set (by simp [Stmt.mods])⟩
    simp only [Stmt.ok] at hs
    split at hs
    · next lo hi ha =>
      simp only [Bool.and_eq_true] at hs
      refine Store.wt_set hσ (fun u hu => ?_)
      rw [ha] at hu
      cases hu
      have hx := hσ a _ ha
      rw [h3] at hx
      simp only [Val.hasTy, Bool.and_eq_true, decide_eq_true_eq] at hx
      rcases AExp.eval_fits hσ hs.2 with ⟨w, hw, tw⟩ | ⟨f, hf, _⟩
      · rw [h2] at hw
        cases hw
        simp only [Val.hasTy, setI_length, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hx.1, setI_range hx.2 tw⟩
      · rw [h2] at hf; cases hf
    · simp at hs
  | seq s t ihs iht =>
    intro Q σ hs hσ hw
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    refine wp_mono s ?_ (ihs hs.1 hσ hw)
    intro σ₁ ⟨h1, hσ₁, ha₁⟩
    refine wp_mono t ?_ (iht hs.2 hσ₁ h1)
    intro σ₂ ⟨h2, hσ₂, ha₂⟩
    refine ⟨h2, hσ₂, fun x hx => ?_⟩
    simp only [Stmt.mods, List.mem_append, not_or] at hx
    rw [ha₂ x hx.2, ha₁ x hx.1]
  | ite l b s t ihs iht =>
    intro Q σ hs hσ ⟨v, hv, h1, h2⟩
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    refine ⟨v, hv, fun e => wp_mono s ?_ (ihs hs.1.2 hσ (h1 e)),
      fun e => wp_mono t ?_ (iht hs.2 hσ (h2 e))⟩
    · exact fun σ' ⟨a, b, c⟩ => ⟨a, b, fun x hx => c x fun hm => hx (by simp [Stmt.mods, hm])⟩
    · exact fun σ' ⟨a, b, c⟩ => ⟨a, b, fun x hx => c x fun hm => hx (by simp [Stmt.mods, hm])⟩
  | «while» l b inv dec s _ =>
    intro Q σ _ _ ⟨hi, hd, hw⟩
    refine ⟨hi, hd, fun σ' ht ha hi' => ?_⟩
    obtain ⟨v, hv, h1, h2⟩ := hw σ' ht ha hi'
    exact ⟨v, hv, h1, fun e => ⟨h2 e, ht, ha⟩⟩
  | assert l b => intro Q σ _ hσ ⟨hb, hq⟩; exact ⟨hb, hq, hσ, fun _ _ => rfl⟩
  | prove l p => intro Q σ _ hσ ⟨hp, hq⟩; exact ⟨hp, hq, hσ, fun _ _ => rfl⟩
  | call l xs f args =>
    intro Q σ hs hσ ⟨vs, fd, h1, h2, h3, h4, hq⟩
    refine ⟨vs, fd, h1, h2, h3, h4, fun rs hr hp => ⟨hq rs hr hp, ?_, ?_⟩⟩
    · simp only [Stmt.ok, h2, Bool.and_eq_true] at hs
      exact Store.wt_setMany hσ hs.2 hr
    · exact fun x hx => Store.get_setMany_of_not_mem hx
  | ret l es => intro Q σ _ _ hw; exact hw

/-- What a verified function guarantees about its body. -/
def Fn.verified (P : Prog) (f : Fn) : Prop :=
  ∀ vs, valsFit vs (tys f.params) = true → f.req.holds (f.entry vs) →
    wp P f.env (f.claim vs) f.body (fun rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs) (fun _ => False)
      (f.entry vs)

/-- `k` can receive results satisfying `R`, or a store satisfying `Q`, without ever faulting,
and results of the whole run satisfy `R₀`. -/
def Kont.safe (P : Prog) (R₀ : List Val → Prop) :
    Kont → TyEnv → List Ty → (List Val → Prop) → (Store → Prop) → Prop
  | .stop, _, _, R, Q => (∀ rs, R rs → R₀ rs) ∧ ∀ σ, ¬ Q σ
  | .seq s k, Γ, T, R, Q =>
    ∃ C Q', s.ok P Γ T = true ∧ (∀ σ, σ.wt Γ → Q σ → wp P Γ C s R Q' σ) ∧ Kont.safe P R₀ k Γ T R Q'
  | .frame xs σ k, _, _, R, Q =>
    (∀ σ, ¬ Q σ) ∧ ∃ Γ' T' R' Q',
      (∀ rs, R rs → xs.length = rs.length ∧ (σ.setMany xs rs).wt Γ' ∧ Q' (σ.setMany xs rs)) ∧
      Kont.safe P R₀ k Γ' T' R' Q'

def Config.safe (P : Prog) (R₀ : List Val → Prop) : Config → Prop
  | .run s k σ =>
    ∃ Γ C T R Q, s.ok P Γ T = true ∧ σ.wt Γ ∧ wp P Γ C s R Q σ ∧ k.safe P R₀ Γ T R Q
  | .done rs => R₀ rs
  | .fault _ => False

theorem unwind_safe {P : Prog} {R₀ : List Val → Prop} {rs : List Val} :
    ∀ {k : Kont} {Γ : TyEnv} {T : List Ty} {R : List Val → Prop} {Q : Store → Prop},
      k.safe P R₀ Γ T R Q → R rs → (unwind rs k).safe P R₀
  | .stop, _, _, _, _, hk, hr => hk.1 rs hr
  | .seq _ k, _, _, _, _, ⟨_, _, _, _, hk⟩, hr => unwind_safe (k := k) hk hr
  | .frame xs σ k, _, _, _, _, ⟨_, Γ', T', R', Q', h, hk⟩, hr => by
    obtain ⟨hl, hσ, hq⟩ := h rs hr
    simp only [unwind, hl, ite_true]
    exact ⟨Γ', none, T', R', Q', rfl, hσ, hq, hk⟩

theorem step_safe {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P)
    {R₀ : List Val → Prop} {c : Config} (hc : c.safe P R₀) : (step P c).safe P R₀ := by
  match c, hc with
  | .done _, hc => exact hc
  | .fault _, hc => exact hc
  | .run s k σ, ⟨Γ, C, T, R, Q, hs, hσ, hw, hk⟩ =>
    have hf := wp_frame s hs hσ hw
    cases s with
    | skip =>
      cases k with
      | seq t k =>
        obtain ⟨C', Q', ht, hq, hk⟩ := hk
        exact ⟨Γ, C', T, R, Q', ht, hσ, hq σ hσ hw, hk⟩
      | stop => exact (hk.2 σ hw).elim
      | frame => exact (hk.1 σ hw).elim
    | assign l x e =>
      obtain ⟨v, hv, hq, ht, _⟩ := hf
      simp only [step, hv]
      exact ⟨Γ, C, T, R, Q, rfl, ht, hq, hk⟩
    | assignB l x b =>
      obtain ⟨v, hv, hq, ht, _⟩ := hf
      simp only [step, hv]
      exact ⟨Γ, C, T, R, Q, rfl, ht, hq, hk⟩
    | fill l a e i =>
      obtain ⟨v, n, h1, h2, hq, ht, _⟩ := hf
      simp only [step, h1, h2, Res.int]
      exact ⟨Γ, C, T, R, Q, rfl, ht, hq, hk⟩
    | store l a i e =>
      obtain ⟨n, v, xs, h1, h2, h3, h4, hq, ht, _⟩ := hf
      simp only [step, h1, h2, h3, h4, Res.int, ite_true]
      exact ⟨Γ, C, T, R, Q, rfl, ht, hq, hk⟩
    | seq s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      exact ⟨Γ, C, T, R, wp P Γ C t R Q, hs.1, hσ, hw, C, Q, hs.2, fun _ _ h => h, hk⟩
    | ite l b s t =>
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      obtain ⟨v, hv, h1, h2⟩ := hw
      cases v <;> simp only [step, hv]
      · exact ⟨Γ, C, T, R, Q, hs.2, hσ, h2 rfl, hk⟩
      · exact ⟨Γ, C, T, R, Q, hs.1.2, hσ, h1 rfl, hk⟩
    | «while» l b inv dec s =>
      have hloop := hs
      simp only [Stmt.ok, Bool.and_eq_true] at hs
      obtain ⟨hi, hd, hw⟩ := hw
      obtain ⟨v, hv, h1, h2⟩ := hw σ hσ (fun _ _ => rfl) hi
      cases v <;> simp only [step, hv]
      · exact ⟨Γ, C, T, R, Q, rfl, hσ, h2 rfl, hk⟩
      · refine ⟨Γ, C, T, R, _, hs.2, hσ, wp_frame s hs.2 hσ (h1 rfl), C, Q, hloop, ?_, hk⟩
        intro σ₁ _ ⟨⟨hi₁, _⟩, _, ha₁⟩
        refine ⟨hi₁, hd, fun σ₂ ht₂ ha₂ => hw σ₂ ht₂ fun x hx => ?_⟩
        rw [ha₂ x hx, ha₁ x hx]
    | assert l b =>
      obtain ⟨hb, hq⟩ := hw
      simp only [step, hb]
      exact ⟨Γ, C, T, R, Q, rfl, hσ, hq, hk⟩
    | prove l p => exact ⟨Γ, C, T, R, Q, rfl, hσ, hw.2, hk⟩
    | call l xs f args =>
      obtain ⟨vs, fd, hvs, hfd, hreq, _, hq⟩ := hf
      have hmem := List.mem_of_getElem? hfd
      have hfok := Fn.ok_iff (List.all_eq_true.mp hP fd hmem)
      simp only [Stmt.ok, hfd, Bool.and_eq_true] at hs
      have tvs : valsFit vs (tys fd.params) = true := by
        rcases evalArgs_typed hσ args _ hs.1 with ⟨ws, hws, tws⟩ | ⟨e, he, _⟩
        · rw [hvs] at hws; cases hws; exact tws
        · rw [hvs] at he; cases he
      have hlen : vs.length = fd.params.length := by simpa [tys] using valsFit_length tvs
      simp only [step, hvs, hfd, hlen, ite_true]
      refine ⟨fd.env, _, tys fd.rets, _, _, hfok.body, Fn.entry_wt hfok tvs, hV fd hmem vs tvs hreq,
        fun _ h => h, Γ, T, R, Q, ?_, hk⟩
      intro rs ⟨tr, hp⟩
      obtain ⟨h1, h2, _⟩ := hq rs tr hp
      exact ⟨by rw [retsFit_length hs.2, valsFit_length tr], h2, h1⟩
    | ret l es =>
      obtain ⟨rs, hrs, hr⟩ := hw
      simp only [step, hrs]
      exact unwind_safe hk hr

theorem runN_safe {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P)
    {R₀ : List Val → Prop} : ∀ (n : Nat) {c : Config}, c.safe P R₀ → (runN P n c).safe P R₀
  | 0, _, hc => hc
  | n + 1, _, hc => runN_safe hP hV n (step_safe hP hV hc)

theorem start_safe {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P) {f : Fn} (hf : f ∈ P)
    {vs : List Val} (hv : valsFit vs (tys f.params) = true) (hreq : f.req.holds (f.entry vs)) (n : Nat) :
    (runN P n (f.start vs)).safe P fun rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs :=
  have hfok := Fn.ok_iff (List.all_eq_true.mp hP f hf)
  runN_safe hP hV n ⟨f.env, _, tys f.rets, _, _, hfok.body, Fn.entry_wt hfok hv, hV f hf vs hv hreq, fun _ h => h,
    fun _ h => h⟩

/-- If every function is verified, no run from a state that satisfies `req` ever faults, and
if it returns, the results have the right types and satisfy `ens`. -/
theorem wp_safe {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P) {f : Fn} (hf : f ∈ P)
    {vs : List Val} (hv : valsFit vs (tys f.params) = true) (hreq : f.req.holds (f.entry vs))
    (n : Nat) :
    match runN P n (f.start vs) with
    | .run _ _ _ => True
    | .done rs => valsFit rs (tys f.rets) = true ∧ f.post vs rs
    | .fault _ => False := by
  have h := start_safe hP hV hf hv hreq n
  split <;> simp_all [Config.safe]

/-- The next step of `c` relies on a contract that is false: a `prove`, the invariant of a loop, which counts every time
that the loop is about to evaluate its condition, or the types or the contract of the arguments of a call. -/
def Config.broken (P : Prog) : Config → Prop
  | .run (.prove _ p) _ σ => ¬ p.holds σ
  | .run (.while _ _ inv _ _) _ σ => ¬ inv.holds σ
  | .run (.call _ _ f args) _ σ =>
    ∃ vs fd, evalArgs σ args = .ok vs ∧ P[f]? = some fd ∧
      ¬ (valsFit vs (tys fd.params) = true ∧ fd.req.holds (fd.entry vs))
  | _ => False

theorem Config.safe.not_broken {P : Prog} {R₀ : List Val → Prop} {c : Config} (h : c.safe P R₀) : ¬ c.broken P := by
  match c, h with
  | .done _, _ | .fault _, _ => exact id
  | .run s k σ, ⟨Γ, C, T, R, Q, hs, hσ, hw, _⟩ =>
    cases s with
    | prove l p => exact fun hb => hb hw.1
    | «while» l b inv dec s => exact fun hb => hb hw.1
    | call l xs f args =>
      rintro ⟨vs, fd, h1, h2, h3⟩
      obtain ⟨vs', fd', h4, h5, h6, _⟩ := hw
      rw [h1] at h4; cases h4
      rw [h2] at h5; cases h5
      simp only [Stmt.ok, h2, Bool.and_eq_true] at hs
      rcases evalArgs_typed hσ args _ hs.1 with ⟨ws, hws, tws⟩ | ⟨e, he, _⟩
      · rw [h1] at hws; cases hws; exact h3 ⟨tws, h6⟩
      · rw [h1] at he; cases he
    | _ => exact id

/-- If every function is verified, no run from a state that satisfies `req` comes to a contract that is false. -/
theorem wp_claims {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P) {f : Fn} (hf : f ∈ P)
    {vs : List Val} (hv : valsFit vs (tys f.params) = true) (hreq : f.req.holds (f.entry vs)) (n : Nat) :
    ¬ (runN P n (f.start vs)).broken P :=
  (start_safe hP hV hf hv hreq n).not_broken

end Troth
