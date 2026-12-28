import Troth.Hoare

/-!
# Troth Core: total correctness

`wp_total`: a verified function that claims to return does return, after finitely many steps.
-/

namespace Troth

def Reaches (P : Prog) (c c' : Config) : Prop := ∃ n, runN P n c = c'

theorem runN_add (P : Prog) : ∀ (a b : Nat) (c : Config), runN P (a + b) c = runN P b (runN P a c)
  | 0, b, c => by simp [runN]
  | a + 1, b, c => by rw [Nat.succ_add, runN, runN, runN_add P a b]

theorem Reaches.trans {P : Prog} {a b c : Config} : Reaches P a b → Reaches P b c → Reaches P a c
  | ⟨m, h1⟩, ⟨n, h2⟩ => ⟨m + n, by rw [runN_add, h1, h2]⟩

theorem Reaches.refl {P : Prog} {c : Config} : Reaches P c c := ⟨0, rfl⟩

theorem Reaches.step {P : Prog} {a b c : Config} (h : Troth.step P a = b) : Reaches P b c → Reaches P a c
  | ⟨n, h2⟩ => ⟨n + 1, by rw [runN, h, h2]⟩

/-- The statement finishes, by falling through or by returning. -/
def Finishes (P : Prog) (R : List Val → Prop) (Q : Store → Prop) (s : Stmt) (σ : Store) (k : Kont) :
    Prop :=
  (∃ σ', Q σ' ∧ Reaches P (.run s k σ) (.run .skip k σ')) ∨
  (∃ rs, R rs ∧ Reaches P (.run s k σ) (unwind rs k))

theorem Finishes.step {P : Prog} {R : List Val → Prop} {Q : Store → Prop} {s s' : Stmt}
    {σ σ' : Store} {k : Kont} (h : Troth.step P (.run s k σ) = .run s' k σ') :
    Finishes P R Q s' σ' k → Finishes P R Q s σ k
  | .inl ⟨σ₁, hq, hr⟩ => .inl ⟨σ₁, hq, .step h hr⟩
  | .inr ⟨rs, hr, h2⟩ => .inr ⟨rs, hr, .step h h2⟩

theorem Finishes.skip {P : Prog} {R : List Val → Prop} {Q : Store → Prop} {σ : Store} {k : Kont}
    (h : Q σ) : Finishes P R Q .skip σ k := .inl ⟨σ, h, .refl⟩

/-- Calls of `g` with the claim `(r, m)` return. -/
def Returns (P : Prog) (g : Fn) (r : Nat) (m : Int) : Prop :=
  ∀ vs, valsFit vs (tys g.params) = true → g.req.holds (g.entry vs) → g.claim vs = some (r, m) →
    ∀ k, ∃ rs, valsFit rs (tys g.rets) = true ∧ g.post vs rs ∧
      Reaches P (.run g.body k (g.entry vs)) (unwind rs k)

/-- Order on measures: everything below 0 is minimal. -/
def rk (m : Int) : Nat := (m + 1).toNat

theorem rk_lt {m m' : Int} (h : 0 ≤ m) (h' : m' < m) : rk m' < rk m := by unfold rk; omega

theorem wp_finishes {P : Prog} {r : Nat} {m : Int}
    (IH : ∀ g ∈ P, ∀ r' m', (r' < r ∨ r' = r ∧ rk m' < rk m) → Returns P g r' m')
    {Γ : TyEnv} {T : List Ty} {R : List Val → Prop} :
    ∀ (s : Stmt) {Q : Store → Prop} {σ : Store}, s.ok P Γ T = true → σ.wt Γ →
      wp P Γ (some (r, m)) s R Q σ → ∀ k, Finishes P R Q s σ k := by
  intro s
  induction s with
  | skip => intro Q σ _ _ hw k; exact .skip hw
  | assign l x e =>
    intro Q σ _ _ ⟨v, hv, hq⟩ k
    exact .step (by simp only [Troth.step, hv]) (.skip hq)
  | assignB l x b =>
    intro Q σ _ _ ⟨v, hv, hq⟩ k
    exact .step (by simp only [Troth.step, hv]) (.skip hq)
  | fill l a e i =>
    intro Q σ _ _ ⟨v, n, h1, h2, hq⟩ k
    exact .step (by simp only [Troth.step, h1, h2, Res.int]) (.skip hq)
  | store l a i e =>
    intro Q σ _ _ ⟨n, v, xs, h1, h2, h3, h4, hq⟩ k
    exact .step (by simp only [Troth.step, h1, h2, h3, h4, Res.int, ite_true]) (.skip hq)
  | seq s t ihs iht =>
    intro Q σ hs hσ hw k
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    rcases ihs hs.1 hσ (wp_frame s hs.1 hσ hw) (.seq t k) with ⟨σ₁, ⟨hq, hσ₁, _⟩, h1⟩ | ⟨rs, hr, h1⟩
    · have h2 : Reaches P (.run (.seq s t) k σ) (.run t k σ₁) :=
        .step rfl (.trans h1 (.step rfl .refl))
      rcases iht hs.2 hσ₁ hq k with ⟨σ₂, hq₂, h3⟩ | ⟨rs, hr, h3⟩
      · exact .inl ⟨σ₂, hq₂, .trans h2 h3⟩
      · exact .inr ⟨rs, hr, .trans h2 h3⟩
    · exact .inr ⟨rs, hr, .step rfl h1⟩
  | ite l b s t ihs iht =>
    intro Q σ hs hσ ⟨v, hv, h1, h2⟩ k
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    cases v with
    | true => exact .step (by simp only [Troth.step, hv]) (ihs hs.1.2 hσ (h1 rfl) k)
    | false => exact .step (by simp only [Troth.step, hv]) (iht hs.2 hσ (h2 rfl) k)
  | «while» l b inv dec s ih =>
    intro Q σ hs hσ ⟨hi, hd, hw⟩ k
    simp only [Stmt.ok, Bool.and_eq_true] at hs
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp (hd rfl)
    -- By induction on the measure, from any state that the loop can be in.
    have loop : ∀ (n : Nat) (σ₁ : Store), rk (t.measure σ₁) ≤ n → σ₁.wt Γ → σ.agree s.mods σ₁ →
        inv.holds σ₁ → Finishes P R Q (.while l b inv (some t) s) σ₁ k := by
      intro n
      induction n with
      | zero =>
        intro σ₁ hn hσ₁ ha₁ hi₁
        obtain ⟨v, hv, h1, h2⟩ := hw σ₁ hσ₁ ha₁ hi₁
        cases v with
        | false => exact .step (by simp only [Troth.step, hv]) (.skip (h2 rfl))
        | true =>
          rcases ih hs.2 hσ₁ (h1 rfl) (.seq (.while l b inv (some t) s) k) with
            ⟨σ₂, ⟨_, hp⟩, _⟩ | ⟨rs, hr, h3⟩
          · have := rk_lt (hp t rfl).1 (hp t rfl).2
            omega
          · exact .inr ⟨rs, hr, .step (by simp only [Troth.step, hv]) h3⟩
      | succ n ihn =>
        intro σ₁ hn hσ₁ ha₁ hi₁
        obtain ⟨v, hv, h1, h2⟩ := hw σ₁ hσ₁ ha₁ hi₁
        cases v with
        | false => exact .step (by simp only [Troth.step, hv]) (.skip (h2 rfl))
        | true =>
          rcases ih hs.2 hσ₁ (wp_frame s hs.2 hσ₁ (h1 rfl)) (.seq (.while l b inv (some t) s) k) with
            ⟨σ₂, ⟨⟨hi₂, hp⟩, hσ₂, ha₂⟩, h3⟩ | ⟨rs, hr, h3⟩
          · have hlt := rk_lt (hp t rfl).1 (hp t rfl).2
            have h4 : Reaches P (.run (.while l b inv (some t) s) k σ₁)
                (.run (.while l b inv (some t) s) k σ₂) :=
              .step (by simp only [Troth.step, hv]) (.trans h3 (.step rfl .refl))
            rcases ihn σ₂ (by omega) hσ₂ (fun x hx => by rw [ha₂ x hx, ha₁ x hx]) hi₂ with
              ⟨σ₃, hq, h5⟩ | ⟨rs, hr, h5⟩
            · exact .inl ⟨σ₃, hq, .trans h4 h5⟩
            · exact .inr ⟨rs, hr, .trans h4 h5⟩
          · exact .inr ⟨rs, hr, .step (by simp only [Troth.step, hv]) h3⟩
    exact loop _ σ (Nat.le_refl _) hσ (fun _ _ => rfl) hi
  | assert l b =>
    intro Q σ _ _ ⟨hb, hq⟩ k
    exact .step (by simp only [Troth.step, hb]) (.skip hq)
  | prove l p => intro Q σ _ _ ⟨_, hq⟩ k; exact .step rfl (.skip hq)
  | call l xs f args =>
    intro Q σ hs hσ ⟨vs, fd, hvs, hfd, hreq, hc, hq⟩ k
    simp only [Stmt.ok, hfd, Bool.and_eq_true] at hs
    have tvs : valsFit vs (tys fd.params) = true := by
      rcases evalArgs_typed hσ args _ hs.1 with ⟨ws, hws, tws⟩ | ⟨e, he, _⟩
      · rw [hvs] at hws; cases hws; exact tws
      · rw [hvs] at he; cases he
    have hlen : vs.length = fd.params.length := by simpa [tys] using valsFit_length tvs
    obtain ⟨r', m', hcl, hlt⟩ := hc r m rfl
    have hlt' : r' < r ∨ r' = r ∧ rk m' < rk m := hlt.imp id fun h => ⟨h.1, rk_lt h.2.1 h.2.2⟩
    obtain ⟨rs, trs, hp, h1⟩ :=
      IH fd (List.mem_of_getElem? hfd) r' m' hlt' vs tvs hreq hcl (.frame xs σ k)
    refine .inl ⟨_, hq rs trs hp, .step (by simp only [Troth.step, hvs, hfd, hlen, ite_true]; rfl) ?_⟩
    have : xs.length = rs.length := by rw [retsFit_length hs.2, valsFit_length trs]
    simpa only [unwind, this, ite_true] using h1
  | ret l es =>
    intro Q σ _ _ ⟨rs, hrs, hr⟩ k
    exact .inr ⟨rs, hr, .step (by simp only [Troth.step, hrs]) .refl⟩

theorem claims_return {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P) :
    ∀ (r n : Nat) (g : Fn), g ∈ P → ∀ m, rk m = n → Returns P g r m := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ihr =>
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro g hg m hm vs hv hreq hc k
      have hfok := Fn.ok_iff (List.all_eq_true.mp hP g hg)
      have hw := hV g hg vs hv hreq
      rw [hc] at hw
      have hf := wp_finishes (r := r) (m := m) (fun g' hg' r' m' h => by
        rcases h with h | ⟨rfl, h⟩
        · exact ihr r' h (rk m') g' hg' m' rfl
        · exact ihn (rk m') (hm ▸ h) g' hg' m' rfl) g.body hfok.body (Fn.entry_wt hfok hv) hw k
      rcases hf with ⟨_, h, _⟩ | ⟨rs, h, h1⟩
      · exact h.elim
      · exact ⟨rs, h.1, h.2, h1⟩

/-- A verified function that has a measure returns, with results that satisfy `ens`. -/
theorem wp_total {P : Prog} (hP : P.ok = true) (hV : ∀ f ∈ P, f.verified P) {f : Fn} (hf : f ∈ P)
    (hd : f.dec.isSome = true) {vs : List Val} (hv : valsFit vs (tys f.params) = true)
    (hreq : f.req.holds (f.entry vs)) :
    ∃ n rs, runN P n (f.start vs) = .done rs ∧ valsFit rs (tys f.rets) = true ∧ f.post vs rs := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨rs, h1, h2, n, h3⟩ := claims_return hP hV d.1 _ f hf _ rfl vs hv hreq
    (by simp only [Fn.claim, hd, Option.map_some]; rfl) .stop
  exact ⟨n, rs, h3, h1, h2⟩

end Troth
