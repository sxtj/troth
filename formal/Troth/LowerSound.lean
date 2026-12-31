import Troth.LowerCall
import Troth.Check
import Troth.Fuel

/-!
# The lowering keeps the meaning

`Exp.lower_run` is the simulation for expressions and `Fn.lower_run` the one for functions. Together with
`verified_sound` and `verified_total` they give `source_sound` and `source_total`: what `trothck` accepts is
true of the source program.
-/

namespace Troth.Src

variable {E : Store} {audit : Bool} {holds : Spec → Env → Bool}

theorem direct_run {C : Ctx} {P : Troth.Prog} {n : Nat} {call : Nat → List Val → End} {e : Exp} {l : Nat} {t : Ty}
    {xs : List Var} {s : Stmt} (h : (do if (← e.ty C).like t then (← e.code C).assign l xs else none) = some s) :
    ∀ {env : Env} {σ : Store}, C.Rel E env σ →
      (∃ v, e.run call holds n env = .ok v env ∧ v.like t = true ∧
        ∀ k, Reaches P (.run s k σ) (.run .skip k (σ.setMany xs (v.leaves t)))) ∨
      ∃ f, e.run call holds n env = .fault f ∧ ∀ k, Reaches P (.run s k σ) (.fault f) := by
  simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
  obtain ⟨t', ht, hl, c, hc, h⟩ := h
  intro env σ rel
  rcases (Exp.code_run rel call holds n e hc ht).2 with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
  · exact .inl ⟨v, h1, Val.like_like h2 hl, (Code.assign_run h).1 _ (Val.leaves_like h2 hl ▸ h3)⟩
  · exact .inr ⟨f, h1, (Code.assign_run h).2 _ h3⟩

theorem Dest.mono {C : Ctx} {t : Ty} {xs : List Var} {m m' : Nat} (D : Dest C t xs m) (h : m ≤ m') : Dest C t xs m' :=
  ⟨D.distinct, D.length, fun x hx => ⟨(D.range x hx).1, Nat.lt_of_lt_of_le (D.range x hx).2 h⟩⟩

theorem Keeps.then {C : Ctx} {m m' : Nat} {xs : List Var} {σ₁ σ₂ σ₃ : Store} (h : Keeps C m [] σ₁ σ₂)
    (h' : Keeps C m' xs σ₂ σ₃) (hm : m ≤ m') : Keeps C m xs σ₁ σ₃ := by
  simpa using h.trans h' hm

theorem Done.before {C : Ctx} {t : Ty} {xs : List Var} {m m' : Nat} {σ σ' σ'' : Store} {v : Val} {env : Env}
    (h : Done C E t xs m' σ' v env σ'') (K : Keeps C m [] σ σ') (hm : m ≤ m') : Done C E t xs m σ v env σ'' :=
  ⟨h.1, h.2.1, h.2.2.1, K.then h.2.2.2 hm⟩

/-- A write to a place changes nothing after the source variables. -/
theorem Keeps.place {C : Ctx} {m : Nat} {σ σ' : Store} {env : Env} {p : Place} {ys : List Var} {t : Ty}
    {vs : List Troth.Val} (K : Keeps C m [] σ σ') (rel : C.Rel E env σ') (hp : p.slots C = some (ys, t)) :
    Keeps C m [] σ (σ'.setMany ys vs) := by
  intro y h1 h2 h3
  rw [Store.get_setMany_of_not_mem, K y h1 h2 h3]
  intro hy
  have := ((Place.slots_read rel hp).2.2 y hy).2
  simp only [Ctx.limit] at h1
  omega

theorem reads_split (σ : Store) (n : Nat) (xs : List Var) :
    reads σ xs = reads σ (xs.take n) ++ reads σ (xs.drop n) := by rw [← reads_append, List.take_append_drop]

/-- Sets the tag `x` and clears `zs`, the variables of the side that isn't there. The other side is in `ys`. -/
theorem tagged_run {P : Troth.Prog} {l : Nat} {i : Int} {x : Var} {ys zs : List Var} {ts : List Troth.Ty} {σ : Store}
    (hy : x ∉ ys) (hz : x ∉ zs) (hd : ∀ z ∈ zs, z ∉ ys) (hzs : distinct zs = true) (hl : zs.length = ts.length) :
    let σ' := (σ.set x (.int i)).setMany zs (ts.map Troth.Ty.default)
    (∀ k, Reaches P (.run ((Stmt.assign l x (.lit i)).then (clear l zs ts)) k σ) (.run .skip k σ')) ∧
    (σ'.get x = .int i ∧ reads σ' ys = reads σ ys) ∧ reads σ' zs = ts.map Troth.Ty.default ∧
    (∀ {C : Ctx} {env : Env} {xs : List Var}, (∀ y : Nat, y ∈ x :: xs → C.limit ≤ y) → (∀ {y}, y ∈ zs → y ∈ xs) →
      C.Rel E env σ → C.Rel E env σ') ∧
    ∀ {C : Ctx} {m : Nat} {xs : List Var} {σ₀ : Store}, (∀ {y}, y ∈ ys → y ∈ xs) → (∀ {y}, y ∈ zs → y ∈ xs) →
      Keeps C m ys σ₀ σ → Keeps C m (x :: xs) σ₀ σ' := by
  refine ⟨fun k => then_reaches (by simp) (fun _ => .step rfl .refl) (fun k => clear_run hl k) k, ⟨?_, ?_⟩,
    reads_setMany hzs (by simpa using hl), ?_, ?_⟩
  · rw [Store.get_setMany_of_not_mem hz, Store.get_set, ite_eq_left rfl]
  · rw [reads_setMany_of_not_mem fun y h h' => hd y h' h]
    exact List.map_congr_left fun y h => by rw [Store.get_set, ite_eq_right fun e : y = x => hy (e ▸ h)]
  · intro C env xs h1 h2 rel
    exact Rel.setMany (fun y h => h1 y (.tail _ (h2 h)))
      (Rel.setMany (xs := [x]) (vs := [.int i]) (fun y h => h1 y (by simp_all)) rel)
  · intro C m xs σ₀ h1 h2 K y h3 h4 h5
    simp only [List.mem_cons, not_or] at h5
    rw [Store.get_setMany_of_not_mem fun h => h5.2 (h2 h), Store.get_set, ite_eq_right h5.1]
    exact K y h3 h4 fun h => h5.2 (h1 h)

theorem comps_tuple : ∀ vs : List Val, (tuple vs).comps = vs
  | [] => rfl
  | v :: vs => by rw [tuple, Val.comps, comps_tuple vs]

theorem tuple_append : ∀ {ts us : List Ty} {v w : Val}, v.like (tupleTy ts) = true → w.like (tupleTy us) = true →
    ∃ u : Val, u.comps = v.comps ++ w.comps ∧ u.like (tupleTy (ts ++ us)) = true ∧ u.leaves (tupleTy (ts ++ us)) = v.leaves (tupleTy ts) ++ w.leaves (tupleTy us)
  | [], us, v, w, hv, hw => by
    obtain rfl := Val.like_unit hv
    exact ⟨w, rfl, hw, rfl⟩
  | t :: ts, us, v, w, hv, hw => by
    obtain ⟨a, b, rfl, ha, hb⟩ := Val.like_pair hv
    obtain ⟨u, h1, h2, h3⟩ := tuple_append hb hw
    exact ⟨.pair a u, by simp [Val.comps, h1], by simp [Val.like, tupleTy, ha, h2],
      by simp [Val.leaves, tupleTy, h3]⟩

theorem Fn.split (f : Fn) : f.params.take f.vals ++ f.refs = f.params := List.take_append_drop ..

/-- After a write to a place, new variables still hold what they did. -/
theorem Done.place {C : Ctx} {t u : Ty} {xs ys : List Var} {m : Nat} {σ σ' : Store} {v w : Val} {env : Env} {p : Place}
    (h : Done C E t xs m σ v env σ') (hx : ∀ x : Nat, x ∈ xs → C.limit ≤ x) (hp : p.slots C = some (ys, u))
    (hw : w.like u = true) : Done C E t xs m σ v (p.write env w) (σ'.setMany ys (w.leaves u)) := by
  have low : ∀ y : Nat, y ∈ ys → y < C.limit := fun y hy => ((Place.slots_read h.2.2.1 hp).2.2 y hy).2
  refine ⟨h.1, ?_, Place.slots_write h.2.2.1 hp hw, ?_⟩
  · rw [reads_setMany_of_not_mem, h.2.1]
    exact fun y hy hy' => absurd (low y hy') (Nat.not_lt_of_le (hx y hy))
  · intro y h1 h2 h3
    rw [Store.get_setMany_of_not_mem fun hy => absurd (low y hy) (Nat.not_lt_of_le h1), h.2.2.2 y h1 h2 h3]

theorem conj_holds {ps : List Form} {p : Form} {σ : Store} : (conj ps p).holds σ ↔ (∀ q ∈ ps, q.holds σ) ∧ p.holds σ := by
  induction ps with
  | nil => simp [conj]
  | cons q ps ih =>
    simp only [conj, Form.holds] at ih
    simp [conj, Form.holds, Form.eval, ih, and_assoc]

variable {C : Ctx} {P : Troth.Prog} {n : Nat} {call : Nat → List Val → End}

theorem Exp.lower_run (calls : CallOk audit C.P P call n)
    (judge : ∀ {p : Spec} {q : Form} {env : Env} {σ : Store}, p.form C.scope = some q → C.Rel E env σ →
      holds p env = false → audit = true ∧ ¬ q.holds σ) :
    ∀ (e : Exp) (l : Nat), Low.Ok audit C E P n (e.run call holds n) (e.lower C l) := by
  have direct : ∀ {e : Exp} {l : Nat} {t : Ty} {xs : List Var} {m : Nat} {s : Stmt},
      (do if (← e.ty C).like t then (← e.code C).assign l xs else none) = some s → Dest C t xs m →
      ∀ {env : Env} {σ : Store}, C.Rel E env σ → Sim audit P C.Returns n (e.run call holds n env) (Done C E t xs m σ) s σ := by
    intro e l t xs m s h D env σ rel k
    rcases direct_run (P := P) (n := n) (call := call) (holds := holds) h rel with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩ <;> rw [h1]
    · exact ⟨_, Done.of_setMany D h2 rel (fun _ _ _ _ => rfl) (fun _ => rfl), h3 k⟩
    · exact h3 k
  have start : ∀ {e : Exp} {l : Nat} {t : Ty} {xs : List Var} {m m' : Temps} {s : Stmt} {rest : Option (Stmt × Temps)},
      (match (do if (← e.ty C).like t then (← e.code C).assign l xs else none) with
        | some s => some (s, m)
        | none => rest) = some (s, m') → Dest C t xs m.next →
      (m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store}, C.Rel E env σ →
        Sim audit P C.Returns n (e.run call holds n env) (Done C E t xs m.next σ) s σ) ∨ rest = some (s, m') := by
    intro e l t xs m m' s rest h D
    split at h
    · next s' hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨Nat.le_refl _, direct hs D⟩
    · exact .inr h
  -- How to finish after `atoms`: the parts `zs` go to `xs`.
  have copy : ∀ {l : Nat} {t u : Ty} {xs zs : List Var} {m : Nat} {s : Stmt} {v : Val} {env : Env} {σ σ' : Store},
      assigns l xs (zs.map .var) = some s → Dest C t xs m → v.like u = true → u.like t = true →
      reads σ' zs = v.leaves u → C.Rel E env σ' → Keeps C m [] σ σ' → Sim audit P C.Returns n (.ok v env) (Done C E t xs m σ) s σ' := by
    intro l t u xs zs m s v env σ σ' h D hv hl hr rel K k
    exact ⟨_, Done.of_setMany D (Val.like_like hv hl) rel K (fun _ => rfl),
      (assigns_run h).1 _ (by rw [evalArgs_vars, hr, Val.leaves_like hv hl]) k⟩
  intro e
  induction e with
  | unit | lit | var =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    · simp at h
  | «at» l' a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    exact iha l' h hm D
  | pair a b iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next ta tb _ =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, m₁⟩, h1, ⟨s₂, m₂⟩, h2, rfl, rfl⟩ := h
    have hd := distinct_take ta.width D.distinct
    have hw : xs.length = ta.width + tb.width := D.length
    have D₁ : Dest C ta (xs.take ta.width) m.next :=
      ⟨hd.1, by rw [List.length_take]; omega, fun x hx => D.range x (List.mem_of_mem_take hx)⟩
    obtain ⟨g1, r1⟩ := iha l h1 hm D₁
    have D₂ : Dest C tb (xs.drop ta.width) m₁.next :=
      ⟨hd.2.1, by rw [List.length_drop]; omega, fun x hx =>
        ⟨(D.range x (List.mem_of_mem_drop hx)).1, Nat.lt_of_lt_of_le (D.range x (List.mem_of_mem_drop hx)).2 g1⟩⟩
    obtain ⟨g2, r2⟩ := ihb l h2 (Nat.le_trans hm g1) D₂
    refine ⟨Nat.le_trans g1 g2, ?_⟩
    intro env σ rel
    refine (r1 rel).then ?_
    rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
    have h3 := r2 v3 k
    cases ho : b.run call holds n env₁ with
    | ok w env₂ =>
      rw [ho] at h3
      obtain ⟨σ₂, ⟨w1, w2, w3, w4⟩, h4⟩ := h3
      refine ⟨σ₂, ⟨by simp [Val.like, v1, w1], ?_, w3, ?_⟩, h4⟩
      · have h5 : reads σ₂ (xs.take ta.width) = reads σ₁ (xs.take ta.width) := by
          refine List.map_congr_left fun x hx => w4 x (D₁.range x hx).1 ?_ fun h => hd.2.2 x h hx
          exact Nat.lt_of_lt_of_le (D₁.range x hx).2 g1
        rw [← List.take_append_drop ta.width xs]
        simp only [reads] at h5 v2 w2
        simp only [reads, List.map_append, h5, v2, w2, Val.leaves]
      · have := v4.trans w4 g1
        rwa [List.take_append_drop] at this
    | ret w env₂ => rw [ho] at h3; exact h3
    | fault f => rw [ho] at h3; exact h3
    | broken => rw [ho] at h3; exact h3
    | timeout => rw [ho] at h3; exact h3
  | fst a iha | snd a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s₁, ys, ta, m₁⟩, h1, h⟩ := h
    split at h <;> try simp only [reduceCtorEq] at h
    next heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hl, s₂, h2, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := atoms_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine (r1 rel).then ?_
    rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair v1
    simp only [Val.leaves] at v2
    first
    | exact copy h2 D hx hl (by
        simp only [reads] at v2 ⊢; rw [List.map_take, v2, ← Val.width hx, List.take_left]; rfl) v3 v4
    | exact copy h2 D hy hl (by
        simp only [reads] at v2 ⊢; rw [List.map_drop, v2, ← Val.width hx, List.drop_left]; rfl) v3 v4
  | prim p a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, ys, ta, m₁⟩, h1, u, hu, hl, s₂, h2, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := atoms_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine (r1 rel).then ?_
    rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
    rcases Prim.stmt_run (P := P) h2 hu v1 v2 with ⟨w, h3, h4, σ₂, h5, h6⟩ | ⟨f, h3, h4⟩ <;> rw [h3]
    · exact ⟨σ₂, Done.of_setMany D (Val.like_like h4 hl) v3 v4 (Val.leaves_like h4 hl ▸ h5), h6 k⟩
    · exact h4 k
  | inl u a iha | inr u a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next ta tb x xs _ =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, m₁⟩, h1, rfl, rfl⟩ := h
    have hd := D.distinct
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
    have ht := distinct_take ta.width hd.2
    have hw : xs.length = ta.width + tb.width := by simpa [Ty.width] using D.length
    first
    | have D₁ : Dest C ta (xs.take ta.width) m.next :=
        ⟨ht.1, by rw [List.length_take]; omega, fun y hy => D.range y (.tail _ (List.mem_of_mem_take hy))⟩
      obtain ⟨g1, r1⟩ := iha l h1 hm D₁
      refine ⟨g1, fun {env σ} rel => (r1 rel).then ?_⟩
      rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
      obtain ⟨w1, w2, w3, w4, w5⟩ := tagged_run (P := P) (l := l) (i := 0) (ys := xs.take ta.width) (ts := tb.leaves)
        (σ := σ₁) (fun h => hd.1 (List.mem_of_mem_take h)) (fun h => hd.1 (List.mem_of_mem_drop h)) ht.2.2 ht.2.1
        (by rw [List.length_drop, Ty.leaves_length]; omega)
      refine ⟨_, ⟨v1, ?_, w4 (fun y hy => (D.range y hy).1) (List.mem_of_mem_drop) v3, w5 (List.mem_of_mem_take) (List.mem_of_mem_drop) v4⟩, w1 k⟩
      show Store.get _ x :: reads _ xs = _
      rw [reads_split _ ta.width xs, w2.1, w2.2, w3, v2]
      rfl
    | have D₁ : Dest C tb (xs.drop ta.width) m.next :=
        ⟨ht.2.1, by rw [List.length_drop]; omega, fun y hy => D.range y (.tail _ (List.mem_of_mem_drop hy))⟩
      obtain ⟨g1, r1⟩ := iha l h1 hm D₁
      refine ⟨g1, fun {env σ} rel => (r1 rel).then ?_⟩
      rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
      obtain ⟨w1, w2, w3, w4, w5⟩ := tagged_run (P := P) (l := l) (i := 1) (ys := xs.drop ta.width) (ts := ta.leaves)
        (σ := σ₁) (fun h => hd.1 (List.mem_of_mem_drop h)) (fun h => hd.1 (List.mem_of_mem_take h))
        (fun y hy hy' => ht.2.2 y hy' hy) ht.1 (by rw [List.length_take, Ty.leaves_length]; omega)
      refine ⟨_, ⟨v1, ?_, w4 (fun y hy => (D.range y hy).1) (List.mem_of_mem_take) v3, w5 (List.mem_of_mem_drop) (List.mem_of_mem_take) v4⟩, w1 k⟩
      show Store.get _ x :: reads _ xs = _
      rw [reads_split _ ta.width xs, w2.1, w2.2, w3, v2]
      rfl
  | case u e p q a b ihe iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s₁, es, te, m₁⟩, h1, h⟩ := h
    split at h <;> try simp only [reduceCtorEq] at h
    next y ys ta tb m₂ ps tp qs tq heq hp hq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨⟨hs, hlp⟩, hlq⟩, left, h2, right, h3, ⟨r, m₃⟩, h4, ⟨r', m₄⟩, h5, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := operandIn_run (ihe l) h1 hm
    obtain ⟨g2, r2⟩ := iha l h4 (Nat.le_trans hm g1) (D.mono g1)
    obtain ⟨g3, r3⟩ := ihb l h5 (Nat.le_trans hm (Nat.le_trans g1 g2)) (D.mono (Nat.le_trans g1 g2))
    refine ⟨Nat.le_trans g1 (Nat.le_trans g2 g3), ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 v3 v4
      refine Sim.keep ?_
      obtain ⟨w, ws, hw, e1, e2⟩ := evalArgs_cons v2
      obtain ⟨e3, e4⟩ := evalArgs_take ta.width e2
      rcases Val.like_sum v1 with ⟨z, rfl, hz⟩ | ⟨z, rfl, hz⟩
      · simp only [Val.leaves, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [← Val.width hz, List.take_left, Val.width hz, Val.leaves_like hz hlp] at e3
        refine Sim.step (t := left.then r) (fun k => by
          simp only [Troth.step, BExp.eval, e1, AExp.eval, Res.int, bind, Except.bind, Cmp.eval]; rfl) ?_
        have r0 : Sim audit P C.Returns n (.ok .unit (p.write env₁ z)) (fun _ env' σ' => env' = p.write env₁ z ∧
            C.Rel E env' σ' ∧ Keeps C m.next [] σ σ') left σ₁ := fun k =>
          ⟨_, ⟨rfl, Place.slots_write v3 hp (Val.like_like hz hlp), v4.place v3 hp⟩, (assigns_run h2).1 _ e3 k⟩
        refine r0.then (f := fun _ env => a.run call holds n env) ?_
        rintro _ _ σ₂ ⟨rfl, h7, h8⟩
        exact (r2 h7).imp fun _ _ _ h => h.before h8 g1
      · simp only [Val.leaves, List.cons.injEq] at hw
        obtain ⟨rfl, rfl⟩ := hw
        rw [← Ty.zeros_length ta, List.drop_left, Ty.zeros_length, Val.leaves_like hz hlq] at e4
        refine Sim.step (t := right.then r') (fun k => by
          simp only [Troth.step, BExp.eval, e1, AExp.eval, Res.int, bind, Except.bind, Cmp.eval]; rfl) ?_
        have r0 : Sim audit P C.Returns n (.ok .unit (q.write env₁ z)) (fun _ env' σ' => env' = q.write env₁ z ∧
            C.Rel E env' σ' ∧ Keeps C m.next [] σ σ') right σ₁ := fun k =>
          ⟨_, ⟨rfl, Place.slots_write v3 hq (Val.like_like hz hlq), v4.place v3 hq⟩, (assigns_run h3).1 _ e4 k⟩
        refine r0.then (f := fun _ env => b.run call holds n env) ?_
        rintro _ _ σ₂ ⟨rfl, h7, h8⟩
        exact (r3 h7).imp fun _ _ _ h => h.before h8 (Nat.le_trans g1 g2)
    · intro σ' e _ he
      obtain ⟨vs, h6⟩ := evalArgs_simple (σ := σ') hs
      rw [h6] at he
      simp at he
  | and a b iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next lo hi x _ =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, c, m₁⟩, h1, ⟨s₂, d, m₂⟩, h2, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := condition_run (iha l) h1 hm
    obtain ⟨g2, r2⟩ := condition_run (ihb l) h2 (Nat.le_trans hm g1)
    refine ⟨Nat.le_trans g1 g2, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro z env₁ σ₁ z1 z2 z3
      cases z with
      | true =>
        refine Sim.step (fun k => by simp only [Troth.step, z1]; rfl) ?_
        refine r2 z2 ?_ ?_
        · intro z' env₂ σ₂ y1 y2 y3 k
          exact ⟨_, Done.of_setMany (v := ofBool z') D rfl y2 (z3.then y3 g1) (fun _ => rfl),
            .step (by simp only [Troth.step, y1]; rfl) .refl⟩
        · intro σ' e he k
          exact .step (by simp only [Troth.step, he]) .refl
      | false =>
        refine Sim.step (fun k => by simp only [Troth.step, z1]; rfl) fun k => ?_
        exact ⟨_, Done.of_setMany (v := ofBool false) D rfl z2 z3 (fun _ => rfl), .step rfl .refl⟩
    · intro σ' e he k
      exact .step (by simp only [Troth.step, he]) .refl
  | or a b iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next lo hi x _ =>
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, c, m₁⟩, h1, ⟨s₂, d, m₂⟩, h2, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := condition_run (iha l) h1 hm
    obtain ⟨g2, r2⟩ := condition_run (ihb l) h2 (Nat.le_trans hm g1)
    refine ⟨Nat.le_trans g1 g2, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro z env₁ σ₁ z1 z2 z3
      cases z with
      | false =>
        refine Sim.step (fun k => by simp only [Troth.step, z1]; rfl) ?_
        refine r2 z2 ?_ ?_
        · intro z' env₂ σ₂ y1 y2 y3 k
          exact ⟨_, Done.of_setMany (v := ofBool z') D rfl y2 (z3.then y3 g1) (fun _ => rfl),
            .step (by simp only [Troth.step, y1]; rfl) .refl⟩
        · intro σ' e he k
          exact .step (by simp only [Troth.step, he]) .refl
      | true =>
        refine Sim.step (fun k => by simp only [Troth.step, z1]; rfl) fun k => ?_
        exact ⟨_, Done.of_setMany (v := ofBool true) D rfl z2 z3 (fun _ => rfl), .step rfl .refl⟩
    · intro σ' e he k
      exact .step (by simp only [Troth.step, he]) .refl
  | ite t' c a b ihc iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, c', m₁⟩, h1, ⟨s₂, m₂⟩, h2, ⟨s₃, m₃⟩, h3, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := condition_run (ihc l) h1 hm
    obtain ⟨g2, r2⟩ := iha l h2 (Nat.le_trans hm g1) (D.mono g1)
    obtain ⟨g3, r3⟩ := ihb l h3 (Nat.le_trans hm (Nat.le_trans g1 g2)) (D.mono (Nat.le_trans g1 g2))
    refine ⟨Nat.le_trans g1 (Nat.le_trans g2 g3), ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro z env₁ σ₁ z1 z2 z3
      refine Sim.keep ?_
      cases z with
      | true =>
        exact Sim.step (fun k => by simp only [Troth.step, z1]) ((r2 z2).imp fun _ _ _ h => h.before z3 g1)
      | false =>
        exact Sim.step (fun k => by simp only [Troth.step, z1])
          ((r3 z2).imp fun _ _ _ h => h.before z3 (Nat.le_trans g1 g2))
    · intro σ' e he
      exact then_fault (by simp) fun k => .step (by simp only [Troth.step, he]) .refl
  | seq a b iha ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, ys, ta, m₁⟩, h1, ⟨s₂, m₂⟩, h2, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := atoms_run (iha l) h1 hm
    obtain ⟨g2, r2⟩ := ihb l h2 (Nat.le_trans hm g1) (D.mono g1)
    refine ⟨Nat.le_trans g1 g2, ?_⟩
    intro env σ rel
    refine (r1 rel).then ?_
    rintro v env₁ σ₁ ⟨_, _, v3, v4⟩
    exact (r2 v3).imp fun _ _ _ h => h.before v4 g1
  | assign p a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next ys tp hp _ =>
    have fin : ∀ {v : Val} {env : Env} {σ σ' : Store}, v.like tp = true → C.Rel E env σ' → Keeps C m.next [] σ σ' →
        Done C E .unit xs m.next σ .unit (p.write env v) (σ'.setMany ys (v.leaves tp)) := by
      intro v env σ σ' hv rel K
      exact Done.unit D (Place.slots_write rel hp hv) (K.place rel hp)
    split at h
    · next s' hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, ?_⟩
      intro env σ rel k
      rcases direct_run (P := P) (n := n) (call := call) (holds := holds) hs rel with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
      · simp only [Exp.run, h1, Out.andThen]
        exact ⟨_, fin h2 rel fun _ _ _ _ => rfl, h3 k⟩
      · simp only [Exp.run, h1, Out.andThen]
        exact h3 k
    · simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨s₁, zs, ta, m₁⟩, h1, hl, s₂, h2, rfl, rfl⟩ := h
      obtain ⟨g1, r1⟩ := atoms_run (iha l) h1 hm
      refine ⟨g1, ?_⟩
      intro env σ rel
      refine (r1 rel).then ?_
      rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
      exact ⟨_, fin (Val.like_like v1 hl) v3 v4, (assigns_run h2).1 _ (by rw [evalArgs_vars, v2, Val.leaves_like v1 hl]) k⟩
  | storeRow p way a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next ys u hp _ =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨zs, tv⟩, hway, ⟨s₁, es, ta, m₁⟩, h1, h⟩ := h
    split at h <;> try simp only [reduceCtorEq] at h
    next i vs lo hi te he ht =>
    dsimp only at he ht
    subst he ht
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Ty.row, bne_iff_ne, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨⟨⟨⟨hl, hf, hw⟩, hd⟩, hz⟩, s₂, h2, rfl, rfl⟩ := h
    simp only [List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, not_or] at hz
    obtain ⟨g1, r1⟩ := atoms_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine (r1 rel).then ?_
    rintro v env₁ σ₁ ⟨v1, v2, v3, v4⟩ k
    obtain ⟨x, e, rfl, hx, he⟩ := Val.like_pair v1
    obtain ⟨i', rfl⟩ := Val.like_int hx
    obtain ⟨q1, q2, _⟩ := Place.slots_read v3 hp
    obtain ⟨rs, hq, hwu, hrs⟩ := Val.like_rows q1
    rw [hq, Val.leaves] at q2
    simp only [reads, List.map_cons, Val.leaves, List.singleton_append, List.cons.injEq] at v2
    obtain ⟨z1, z2, cs, z3, z4, _⟩ := way_reads hway hd q2
    obtain ⟨e1, e2⟩ := Val.elem_like (Val.like_like he hl) hf
    rw [Val.leaves_like he hl, e2] at v2
    simp only [hq]
    have stays : Stays zs (.var i) (.ok (.int i')) σ₁ := fun σ' h' => by simp only [AExp.eval, h' i fun hi => (hz i hi).1 rfl, v2.1]
    rcases rowAt_cases rs i' with ⟨x, r1, r2, r3, r4⟩ | ⟨r1, r2⟩ <;> simp only [r1]
    · obtain ⟨cs, c1, c3, c4, c5⟩ := storeRow_same hway hd q2 hrs r3 e1
      have run := (storeAll_run (P := P) h2 (fun x h => (hz x h).2) z2 v2.2 c1 stays).1
        (fun c hc => r4 c (c3 c hc)) k
      have like : (Val.rows (rs.set i'.toNat (Elem.put e.elem way x))).like (.rows u) = true := by
        refine Val.rows_like (hwu.imp id fun h => by simp [h]) fun y hy => ?_
        exact (List.mem_or_eq_of_mem_set hy).elim (hrs y) fun h => h ▸ c4
      refine ⟨_, ?_, run⟩
      refine Done.unit D ((Place.slots_write v3 hp like).same fun y => (c5 y).symm) fun y y1 y2 y3 => ?_
      rw [c5 y]
      exact v4.place v3 hp y y1 y2 y3
    · -- The part has a column, so the first store checks the index.
      exact (storeAll_run (P := P) h2 (fun x h => (hz x h).2) z2 v2.2 z3 stays).2 (fun c hc => r2 c (z4 c hc)) (by rintro rfl; exact hw z1.symm) k
  | store p a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    next y lo hi hp _ =>
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s₁, es, ta, m₁⟩, h1, h⟩ := h
    split at h <;> try simp only [reduceCtorEq] at h
    next i v _ _ _ _ _ heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := operand_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 v3 v4 k
      obtain ⟨x, z, rfl, hx, hz⟩ := Val.like_pair v1
      obtain ⟨i, rfl⟩ := Val.like_int hx
      obtain ⟨j, rfl⟩ := Val.like_int hz
      obtain ⟨e1, e2⟩ := eval_two v2
      obtain ⟨q1, q2, q3⟩ := Place.slots_read v3 hp
      obtain ⟨ns, hq⟩ := Val.like_arr q1
      simp only [hq, reads, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at q2
      simp only [hq]
      cases hb : inBounds ns i
      · exact .step (by simp only [Troth.step, e1, e2, Res.int, q2, hb]; rfl) .refl
      · refine ⟨σ₁.set y (.arr (setI ns i j)), ?_, .step (by simp only [Troth.step, e1, e2, Res.int, q2, hb, ite_true]) .refl⟩
        have := Place.slots_write (v := .arr (setI ns i j)) v3 hp rfl
        refine Done.unit D this ?_
        intro w h1 h2 _
        rw [← v4 w h1 h2 (by simp)]
        refine Store.get_setMany_of_not_mem (xs := [y]) (vs := [_]) ?_
        intro hw
        have := (q3 w hw).2
        simp only [Ctx.limit] at h1
        omega
    · intro σ' e hk he k
      refine .step ?_ .refl
      simp only [evalArgs, bind] at he
      simp only [Ty.leaves, List.singleton_append, Kinds] at hk
      cases h1 : i.eval σ' with
      | error g =>
        simp only [h1, Except.bind, Except.error.injEq] at he
        simp only [Troth.step, h1, Res.int, he]
      | ok w =>
        have h3 := hk.1 w h1
        cases w <;> simp only [kind, Bool.false_eq_true] at h3
        cases h2 : v.eval σ' with
        | error g =>
          simp only [h1, h2, Except.bind, Except.error.injEq] at he
          simp only [Troth.step, h1, h2, Res.int, he]
        | ok z => simp [h1, h2, Except.bind] at he
  | loop c inv dec body _ ihb =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s₀, c', m₁⟩, h1, h⟩ := h
    split at h <;> try simp only [reduceCtorEq] at h
    next heq =>
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl⟩ := heq
    simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, ys, tb, m₂⟩, h2, I, hI, d, _, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := loop_run h1 (ihb l) h2 hm fun rel h => (judge hI rel h).imp id fun h h' => h (conj_holds.mp h').2
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine (r1 n (Nat.le_refl _) rel).imp ?_
    rintro v env' σ' ⟨rfl, h3, h4⟩
    exact Done.unit D h3 h4
  | ret t' a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, es, ta, m₁⟩, h1, ⟨ys, tp⟩, hp, hl, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := operand_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 v3 _ k
      obtain ⟨rs, h2, h3⟩ := Ctx.returns hp v1 hl v2 v3
      exact ⟨rs, h2, .step (by simp only [Troth.step, h3]) .refl⟩
    · intro σ' e _ he k
      exact .step (by simp only [Troth.step, evalArgs_error he]) .refl
  | assert c ihc =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨s₁, c', m₁⟩, h1, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := condition_run (ihc l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro z env₁ σ₁ z1 z2 z3 k
      cases z with
      | true => exact ⟨σ₁, Done.unit D z2 z3, .step (by simp only [Troth.step, z1]) .refl⟩
      | false => exact .step (by simp only [Troth.step, z1]) .refl
    · intro σ' e he k
      exact .step (by simp only [Troth.step, he]) .refl
  | prove p =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    split at h <;> try simp only [reduceCtorEq] at h
    simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨p', hp, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, ?_⟩
    intro env σ rel k
    simp only [Exp.run]
    cases hb : holds p env
    · exact ⟨(judge hp rel hb).1, _, .refl, (judge hp rel hb).2⟩
    · exact ⟨σ, Done.unit D rel fun _ _ _ _ => rfl, .step rfl .refl⟩
  | call f a p iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨fd, hf, ⟨s₁, es, ta, m₁⟩, h1, ⟨ys, tp, us, m₂⟩, hp, ⟨⟨⟨⟨⟨hl, rfl⟩, hr⟩, hd⟩, ha⟩, hs⟩, rfl, rfl⟩ := h
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha
    obtain ⟨g1, r1⟩ := operandIn_run (iha l) h1 hm
    have g2 := Place.lend_next hp
    have hm₁ := Nat.le_trans hm g1
    refine ⟨Nat.le_trans g1 g2, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 v3 v4
      have L := Place.lend_spec v3 hp hm₁
      -- The steps before the call.
      let checked : Out := if (clashes p.parts).any fun (i, j) => (env₁.get i).toInt == (env₁.get j).toInt then .fault .assert
        else .ok .unit env₁
      let called : Out := match call f (v.comps ++ (p.read env₁).comps) with
        | .done w outs => .ok (.pair w (tuple outs)) env₁
        | .fault f => .fault f
        | .broken => .broken
        | .timeout => .timeout
      have ho : (match p.check env₁ with
          | some e => .fault e
          | none =>
            match call f (v.comps ++ (p.read env₁).comps) with
            | .done w outs => .ok w (p.write env₁ (tuple outs))
            | .fault f => .fault f
            | .broken => .broken
            | .timeout => .timeout : Out) =
          (if us.all (·.inside σ₁) then .ok .unit env₁ else .fault .bounds : Out).andThen fun _ _ =>
            checked.andThen fun _ _ => called.andThen fun v env => .ok v.fst (p.write env v.snd) := by
        simp only [Place.check, hd, L.inside, checked, called]
        cases us.all (·.inside σ₁)
        · rfl
        · cases (clashes p.parts).any fun (i, j) => (env₁.get i).toInt == (env₁.get j).toInt
          · cases call f (v.comps ++ (p.read env₁).comps) <;> rfl
          · rfl
      refine Eq.mpr (congrArg (fun o => Sim audit P C.Returns n o _ _ _) ho) ?_
      refine (takeOut_run (C := C) L.new fun u hu => ?_).when.then ?_
      · obtain ⟨⟨u1, u2, u3, _⟩, u4⟩ := L.lent u hu
        exact ⟨⟨u1, u2, Nat.le_trans hm₁ u3⟩, u4⟩
      rintro _ env₁ σ₂ ⟨inside, rfl, w1, w2, w3⟩
      have old : ∀ y : Nat, y < m₁.next → σ₂.get y = σ₁.get y := by
        intro y hy
        refine w2 y fun h => ?_
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
        exact absurd hy (Nat.not_lt_of_le (L.lent u hu).1.2.2.1)
      have rel₂ := Rel.agree (fun y hy => old y (Nat.lt_of_lt_of_le hy hm₁)) v3
      have v2' : evalArgs σ₂ es = .ok (v.leaves ta) := by
        rcases Bool.or_eq_true_iff.mp hs with h | h
        · rw [w1 (List.isEmpty_iff.mp h), v2]
        · rw [(evalArgs_before old h).1, v2]
      refine (differ_run fun i j hij => ?_).then ?_
      · obtain ⟨q, s, t, h3, h4⟩ := mem_clashes hij
        exact ⟨Place.lend_idx rel₂ hp q i s h3, Place.lend_idx rel₂ hp q j t h4⟩
      rintro _ env₁ σ₂ ⟨rfl, rfl⟩
      -- The call assigns `xs` and `ys`.
      have p2 := L.reads inside σ₂ (fun y hy => old y (Nat.lt_of_lt_of_le hy hm₁)) w3
      obtain ⟨u, u1, u2, u3⟩ := tuple_append (Val.like_like v1 hl) (L.like inside)
      rw [fd.split] at u2 u3
      have he : evalArgs σ₂ (es ++ ys.map .var) = .ok (u.leaves (tupleTy fd.params)) := by
        rw [evalArgs_append, v2', evalArgs_vars, p2, u3, Val.leaves_like v1 hl]
        rfl
      have h2 := calls f fd u hf u2
      rw [u1] at h2
      have r2 : Sim audit P C.Returns n called (fun v env' σ' => env' = env₁ ∧ ∃ w o, v = .pair w o ∧ w.like fd.ret = true ∧
          o.like (tupleTy fd.refs) = true ∧ σ' = (σ₂.setMany xs (w.leaves t)).setMany ys (o.leaves (tupleTy fd.refs)))
          (.call l (xs ++ ys) f (es ++ ys.map .var)) σ₂ := by
        intro k
        simp only [called]
        cases ho : call f (v.comps ++ (p.read env₁).comps) with
        | done w outs =>
          rw [ho] at h2
          obtain ⟨⟨w1, w2⟩, h2⟩ := h2
          have h3 := Val.like_like w1 hr
          have hx : xs.length = (w.leaves fd.ret).length := by rw [D.length, ← Val.width h3, Val.leaves_like w1 hr]
          have hy : ys.length = ((tuple outs).leaves (tupleTy fd.refs)).length := by rw [Val.width w2, L.length]
          have h4 := h2 l (xs ++ ys) _ σ₂ k he (by rw [Fn.leaves, List.length_append, List.length_append, hx, hy])
          rw [Fn.leaves, setMany_append hx, Val.leaves_like w1 hr] at h4
          exact ⟨_, ⟨rfl, w, tuple outs, rfl, w1, w2, rfl⟩, h4⟩
        | fault e => rw [ho] at h2; exact h2 l _ _ σ₂ k he
        | broken => rw [ho] at h2; exact ⟨h2.1, h2.2 l _ _ σ₂ k he⟩
        | timeout => rw [ho] at h2; exact h2 l _ _ σ₂ k he
      refine r2.then ?_
      rintro _ env₁ σ₃ ⟨rfl, w, o, rfl, o1, o2, rfl⟩ k
      have xl : ∀ x : Nat, x ∈ xs → C.limit ≤ x ∧ x < m₁.next := fun x hx =>
        ⟨(D.range x hx).1, Nat.lt_of_lt_of_le (D.range x hx).2 g1⟩
      have yx : ∀ x : Nat, C.limit ≤ x → x < m₁.next → x ∉ ys := fun x h h' hy =>
        (L.vars x hy).elim (Nat.not_lt_of_le h) fun hy => absurd h' (Nat.not_lt_of_le hy.1)
      have ya : ∀ x : Nat, C.limit ≤ x → ∀ u ∈ us, x ≠ u.arr := fun x h u hu e =>
        absurd (L.lent u hu).1.1 (Nat.not_lt_of_le (e ▸ h))
      have rel₃ : C.Rel E env₁ (σ₂.setMany xs (w.leaves t)) := Rel.setMany (fun x hx => (xl x hx).1) rel₂
      refine ⟨_, ?_, putBack_run (fun u hu => ?_) k⟩
      · refine ⟨Val.like_like o1 hr, ?_, Place.lend_write rel₃ hp hm₁ o2 ha, ?_⟩
        · refine .trans (List.map_congr_left fun x hx => ?_)
            (reads_setMany (σ := σ₂) (vs := w.leaves t) D.distinct (by rw [D.length, Val.width (Val.like_like o1 hr)]))
          rw [back_get (ya x (xl x hx).1), Store.get_setMany_of_not_mem (yx x (xl x hx).1 (xl x hx).2)]
        · intro y y1 y2 y3
          have y2' := Nat.lt_of_lt_of_le y2 g1
          rw [back_get (ya y y1), Store.get_setMany_of_not_mem (yx y y1 y2'), Store.get_setMany_of_not_mem y3, old y y2']
          exact v4 y y1 y2 (by simp)
      · obtain ⟨⟨u1, u2, _⟩, ns, i, u3, u4⟩ := L.lent u hu
        obtain ⟨e, he⟩ := Place.lend_tmp v3 hp hm₁ (σ' := σ₂.setMany xs (w.leaves t)) o2 u hu
        have kept : ∀ x : Nat, x < C.limit → x ∉ ys →
            ((σ₂.setMany xs (w.leaves t)).setMany ys (o.leaves (tupleTy fd.refs))).get x = σ₁.get x := by
          intro x h h'
          rw [Store.get_setMany_of_not_mem h', Store.get_setMany_of_not_mem fun hx => absurd h (Nat.not_lt_of_le (xl x hx).1),
            old x (Nat.lt_of_lt_of_le h hm₁)]
        refine ⟨ns, i, e, by rw [kept _ u1 (ha u hu).1, u3], by rw [kept _ u2 (ha u hu).2, u4], he, ?_⟩
        have := List.all_eq_true.mp inside u hu
        simpa only [Lent.inside, u3, u4, Troth.Val.toArr, Troth.Val.toInt] using this
    · intro σ' e hk he k
      -- Only without elements can an argument still be a fault.
      rcases Bool.or_eq_true_iff.mp hs with h | h
      · obtain rfl := List.isEmpty_iff.mp h
        have hc : clashes p.parts = [] := List.eq_nil_iff_forall_not_mem.mpr fun ⟨i, j⟩ hij => by
          obtain ⟨q, s, _, h, _⟩ := mem_clashes hij
          exact Place.lend_none rel hp q i s h
        rw [hc]
        exact .step (by simp only [takeOut, differ, putBack, Stmt.then, Troth.step, evalArgs_error he]) .refl
      · obtain ⟨_, vs, h⟩ := evalArgs_before (σ := σ') (σ' := σ') (fun _ _ => rfl) h
        rw [h] at he
        simp at he

/-! ## Tuples of values -/

theorem widths_cons (t : Ty) (ts : List Ty) : widths (t :: ts) = t.width + widths ts := by simp [widths]
theorem widths_append (ts us : List Ty) : widths (ts ++ us) = widths ts + widths us := by simp [widths]

theorem flat_length : ∀ ts : List Ty, (ts.flatMap Ty.leaves).length = widths ts
  | [] => rfl
  | t :: ts => by simp only [List.flatMap_cons, List.length_append, Ty.leaves_length, flat_length ts, widths_cons]

theorem tuple_width {ts : List Ty} {v : Val} (h : v.like (tupleTy ts) = true) : (v.leaves (tupleTy ts)).length = widths ts := by
  rw [Val.width h]
  clear h
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [tupleTy, Ty.width, ih, widths_cons]

theorem tuple_comps : ∀ {ts : List Ty} {v : Val}, v.like (tupleTy ts) = true → tuple v.comps = v
  | [], v, h => by obtain rfl := Val.like_unit h; rfl
  | _ :: _, v, h => by
    obtain ⟨a, r, rfl, _, hr⟩ := Val.like_pair h
    rw [Val.comps, tuple, tuple_comps hr]

/-- The parts of a tuple of variables. -/
theorem reads_pair {σ : Store} {b n k : Nat} {xs ys : List Troth.Val} (h : reads σ (List.range' b (n + k)) = xs ++ ys)
    (hl : xs.length = n) : reads σ (List.range' b n) = xs ∧ reads σ (List.range' (b + n) k) = ys := by
  rw [← List.range'_append_1, reads_append] at h
  exact List.append_inj h (by simp [reads, hl])

theorem tuple_slots {σ : Store} : ∀ {ts : List Ty} {b : Nat} {v : Val}, v.like (tupleTy ts) = true →
    reads σ (List.range' b (widths ts)) = v.leaves (tupleTy ts) → ∀ {x : Nat} {t : Ty}, ts[x]? = some t →
    (Env.get v.comps x).like t = true ∧
      reads σ (List.range' (b + widths (ts.take x)) t.width) = (Env.get v.comps x).leaves t
  | [], _, _, _, _, _, _, h => by simp at h
  | s :: ts, b, v, hv, hr, x, t, h => by
    obtain ⟨a, r, rfl, ha, hb⟩ := Val.like_pair hv
    rw [widths_cons] at hr
    obtain ⟨h1, h2⟩ := reads_pair hr (Val.width ha)
    cases x with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨ha, h1⟩
    | succ x =>
      simp only [List.getElem?_cons_succ] at h
      have := tuple_slots hb h2 h
      rw [List.take_succ_cons, widths_cons, ← Nat.add_assoc]
      exact this

theorem tuple_length : ∀ {ts : List Ty} {v : Val}, v.like (tupleTy ts) = true → v.comps.length = ts.length
  | [], v, h => by obtain rfl := Val.like_unit h; rfl
  | t :: ts, v, h => by
    obtain ⟨a, r, rfl, _, hr⟩ := Val.like_pair h
    simp [Val.comps, tuple_length hr]

theorem ofVars_is {σ : Store} : ∀ {t : Ty} {b : Nat} {v : Val}, v.like t = true →
    reads σ (List.range' b t.width) = v.leaves t → ∀ ρ, (LVal.ofVars b t).Is σ.get ρ v := by
  intro t
  induction t with
  | unit => intro b v h _ ρ; obtain rfl := Val.like_unit h; exact ⟨rfl, trivial⟩
  | int lo hi =>
    intro b v h hr ρ
    obtain ⟨n, rfl⟩ := Val.like_int h
    simp only [reads, Ty.width, List.range'_one, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at hr
    exact ⟨by simp [LVal.ofVars, LVal.eval, Term.eval, hr], trivial⟩
  | arr lo hi =>
    intro b v h hr ρ
    obtain ⟨xs, rfl⟩ := Val.like_arr h
    simp only [reads, Ty.width, List.range'_one, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at hr
    exact ⟨by simp [LVal.ofVars, LVal.eval, Term.eval, hr, Troth.Val.toArr], trivial⟩
  | pair s t ihs iht =>
    intro b v h hr ρ
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h
    obtain ⟨h1, h2⟩ := reads_pair hr (Val.width hx)
    obtain ⟨s1, s2⟩ := ihs hx h1 ρ
    obtain ⟨t1, t2⟩ := iht hy h2 ρ
    exact ⟨by simp only [LVal.ofVars, LVal.eval, s1, t1], s2, t2⟩
  | sum s t ihs iht =>
    intro b v h hr ρ
    rw [Ty.width, List.range'_succ, reads, List.map_cons] at hr
    unfold LVal.Is
    rcases Val.like_sum h with ⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩ <;> simp only [Val.leaves, List.cons.injEq] at hr
    · have h1 := ihs hx (reads_pair hr.2 (Val.width hx)).1 ρ
      simp [LVal.ofVars, LVal.eval, LVal.Good, Form.eval, Term.eval, hr.1, Cmp.eval, h1.1, h1.2]
    · have h1 := iht hx (reads_pair hr.2 (Ty.zeros_length s)).2 ρ
      simp [LVal.ofVars, LVal.eval, LVal.Good, Form.eval, Term.eval, hr.1, Cmp.eval, h1.1, h1.2]
  | rows t _ =>
    intro b v h hr ρ
    obtain ⟨xs, rfl, hw, hx⟩ := Val.like_rows h
    have : (List.range' b t.width).map (fun y => (σ.get y).toArr) = cols t xs := by
      have := congrArg (List.map Troth.Val.toArr) hr
      simpa [reads, Val.leaves, Function.comp_def, Troth.Val.toArr, Ty.width] using this
    unfold LVal.Is
    simp only [LVal.ofVars, LVal.eval, LVal.Good, List.map_map, Function.comp_def, Term.eval, this, rowsOf_cols ⟨hx, hw⟩, true_and]
    exact ⟨xs, ⟨hx, hw⟩, rfl⟩

theorem valsFrom_is {σ : Store} : ∀ {ts : List Ty} {b : Nat} {v : Val}, v.like (tupleTy ts) = true →
    reads σ (List.range' b (widths ts)) = v.leaves (tupleTy ts) → ∀ {x : Nat} {w : LVal}, (valsFrom b ts)[x]? = some w →
    ∀ ρ, w.Is σ.get ρ (Env.get v.comps x)
  | [], _, _, _, _, _, _, h => by simp [valsFrom] at h
  | s :: ts, b, v, hv, hr, x, w, h => by
    obtain ⟨a, r, rfl, ha, hb⟩ := Val.like_pair hv
    rw [widths_cons] at hr
    obtain ⟨h1, h2⟩ := reads_pair hr (Val.width ha)
    cases x with
    | zero =>
      simp only [valsFrom, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ofVars_is ha h1
    | succ x =>
      simp only [valsFrom, List.getElem?_cons_succ] at h
      exact valsFrom_is hb h2 h

/-- **Columns are equally long**, in every value. The lowering adds these facts to what a function requires, and nobody has to prove
them for a function that isn't called. This is why they are true. -/
theorem evens_hold {σ : Store} : ∀ {t : Ty} {xs : List Var}, (reads σ xs = t.zeros ∨ ∃ v : Val, v.like t = true ∧ reads σ xs = v.leaves t) →
    ∀ p ∈ t.evens xs, p.holds σ := by
  have split : ∀ {xs : List Var} {n : Nat} {vs ws : List Troth.Val}, reads σ xs = vs ++ ws → vs.length = n →
      reads σ (xs.take n) = vs ∧ reads σ (xs.drop n) = ws := by
    rintro xs _ vs ws h rfl
    simp only [reads] at h
    exact ⟨by rw [reads, List.map_take, h, List.take_left], by rw [reads, List.map_drop, h, List.drop_left]⟩
  intro t
  induction t with
  | pair a b iha ihb =>
    intro xs h p hp
    have : ∃ vs ws, reads σ xs = vs ++ ws ∧ vs.length = a.width ∧ (vs = a.zeros ∨ ∃ v : Val, v.like a = true ∧ vs = v.leaves a) ∧
        (ws = b.zeros ∨ ∃ v : Val, v.like b = true ∧ ws = v.leaves b) := by
      rcases h with h | ⟨v, hv, h⟩
      · exact ⟨a.zeros, b.zeros, by rw [h, Ty.zeros, Ty.leaves, List.map_append]; rfl, Ty.zeros_length a, .inl rfl, .inl rfl⟩
      · obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
        exact ⟨_, _, h, Val.width hx, .inr ⟨x, hx, rfl⟩, .inr ⟨y, hy, rfl⟩⟩
    obtain ⟨vs, ws, h1, h2, h3, h4⟩ := this
    obtain ⟨h5, h6⟩ := split h1 h2
    rcases List.mem_append.mp hp with hp | hp
    · exact iha (h5 ▸ h3) p hp
    · exact ihb (h6 ▸ h4) p hp
  | sum a b iha ihb =>
    intro xs h p hp
    cases xs with
    | nil => simp [Ty.evens] at hp
    | cons x xs =>
    have : ∃ vs ws, reads σ xs = vs ++ ws ∧ vs.length = a.width ∧ (vs = a.zeros ∨ ∃ v : Val, v.like a = true ∧ vs = v.leaves a) ∧
        (ws = b.zeros ∨ ∃ v : Val, v.like b = true ∧ ws = v.leaves b) := by
      rcases h with h | ⟨v, hv, h⟩
      · simp only [reads, Ty.zeros, Ty.leaves, List.map_cons, List.map_append, List.cons.injEq] at h
        exact ⟨a.zeros, b.zeros, h.2, Ty.zeros_length a, .inl rfl, .inl rfl⟩
      · rcases Val.like_sum hv with ⟨y, rfl, hy⟩ | ⟨y, rfl, hy⟩ <;> simp only [reads, List.map_cons, Val.leaves, List.cons.injEq] at h
        · exact ⟨_, _, h.2, Val.width hy, .inr ⟨y, hy, rfl⟩, .inl rfl⟩
        · exact ⟨_, _, h.2, Ty.zeros_length a, .inl rfl, .inr ⟨y, hy, rfl⟩⟩
    obtain ⟨vs, ws, h1, h2, h3, h4⟩ := this
    obtain ⟨h5, h6⟩ := split h1 h2
    rcases List.mem_append.mp hp with hp | hp
    · exact iha (h5 ▸ h3) p hp
    · exact ihb (h6 ▸ h4) p hp
  | rows t _ =>
    intro xs h p hp
    cases xs with
    | nil => simp [Ty.evens] at hp
    | cons x xs =>
    have : ∃ n : Nat, ∀ w ∈ reads σ (x :: xs), ∃ c : List Int, w = .arr c ∧ c.length = n := by
      rcases h with h | ⟨v, hv, h⟩
      · exact ⟨0, fun w hw => ⟨[], by rw [h, zeros_rows] at hw; exact List.eq_of_mem_replicate hw, rfl⟩⟩
      · obtain ⟨ys, rfl, _⟩ := Val.like_rows hv
        refine ⟨ys.length, fun w hw => ?_⟩
        rw [h, Val.leaves] at hw
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
        exact ⟨c, rfl, cols_length hc⟩
    obtain ⟨n, h⟩ := this
    simp only [Ty.evens, List.mem_map] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    obtain ⟨c, h1, h2⟩ := h (σ.get y) (List.mem_map_of_mem (.tail _ hy))
    obtain ⟨d, h3, h4⟩ := h (σ.get x) (List.mem_map_of_mem (.head _))
    simp [Form.holds, Form.eval, Term.eval, h1, h3, Troth.Val.toArr, Troth.Val.toInt, Cmp.eval, h2, h4]
  | _ => intro xs _ p hp; simp [Ty.evens] at hp

theorem valsFrom_length : ∀ {ts : List Ty} {b : Var}, (valsFrom b ts).length = ts.length
  | [], _ => rfl
  | _ :: _, _ => congrArg (· + 1) valsFrom_length

theorem valsFrom_get : ∀ {ts : List Ty} {b x : Nat} {w : LVal}, (valsFrom b ts)[x]? = some w →
    ∃ t, ts[x]? = some t ∧ w = .ofVars (b + widths (ts.take x)) t
  | [], _, _, _, h => by simp [valsFrom] at h
  | t :: ts, b, 0, w, h => by
    simp only [valsFrom, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨t, rfl, h.symm⟩
  | t :: ts, b, x + 1, w, h => by
    simp only [valsFrom, List.getElem?_cons_succ] at h
    obtain ⟨u, h1, h2⟩ := valsFrom_get h
    exact ⟨u, by simpa using h1, by rw [h2, List.take_succ_cons, widths_cons, Nat.add_assoc]⟩

theorem default_leaves : ∀ t : Ty, t.default.leaves t = t.leaves.map Troth.Ty.default := by
  intro t
  induction t with
  | pair a b iha ihb => simp only [Ty.default, Val.leaves, Ty.leaves, iha, ihb, List.map_append]
  | sum a b iha _ => simp only [Ty.default, Val.leaves, Ty.leaves, iha, Ty.zeros, List.map_append, List.map_cons, Troth.Ty.default]
  | rows t =>
    have : ∀ c ∈ cols t [], c = [] := fun c hc => List.length_eq_zero_iff.mp (cols_length hc)
    rw [← Ty.zeros, zeros_rows, Ty.default, Val.leaves, ← cols_count (t := t) (xs := []), ← List.map_const']
    exact List.map_congr_left fun c hc => by rw [this c hc]
  | _ => rfl

theorem defaults_tuple : ∀ ts : List Ty, (tuple (ts.map Ty.default)).like (tupleTy ts) = true ∧
    (tuple (ts.map Ty.default)).leaves (tupleTy ts) = (ts.flatMap Ty.leaves).map Troth.Ty.default
  | [] => ⟨rfl, rfl⟩
  | t :: ts => by
    obtain ⟨h1, h2⟩ := defaults_tuple ts
    exact ⟨by simp [tuple, tupleTy, Val.like, Ty.default_like, h1],
      by simp only [List.map_cons, tuple, tupleTy, Val.leaves, default_leaves, h2, List.flatMap_cons, List.map_append]⟩

/-! ## Types with ranges -/

theorem valsFit_append : ∀ {vs ws : List Troth.Val} {ts us : List Troth.Ty}, vs.length = ts.length →
    valsFit (vs ++ ws) (ts ++ us) = (valsFit vs ts && valsFit ws us)
  | [], _, [], _, _ => rfl
  | v :: vs, _, t :: ts, _, h => by
    simp only [List.cons_append, valsFit, valsFit_append (vs := vs) (ts := ts) (by simpa using h), Bool.and_assoc]

theorem Elem.hasTy_iff {x : Elem} : ∀ {t : Ty}, x.hasTy t = true ↔ x.like t = true ∧ x.val.hasTy t = true := by
  induction x with
  | pair a b iha ihb =>
    intro t
    cases t <;> simp only [Elem.hasTy, Elem.like, Bool.and_eq_true, Bool.false_eq_true, false_and, Elem.val, Val.hasTy, iha, ihb]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  | inl a ih | inr a ih =>
    intro t
    cases t <;> simp only [Elem.hasTy, Elem.like, Bool.false_eq_true, false_and, Elem.val, Val.hasTy, ih]
  | _ => intro t; cases t <;> simp [Elem.hasTy, Elem.like, Elem.val, Val.hasTy]

/-- Only for types that the lowering accepts. An array of structs without an integer would have no column. -/
theorem hasTy_like {v : Val} : ∀ {t : Ty}, t.ok = true → v.hasTy t = true → v.like t = true := by
  induction v with
  | pair a b iha ihb =>
    intro t ok h
    cases t <;> simp only [Val.hasTy, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.ok, Bool.and_eq_true] at ok
    simp only [Val.like, iha ok.1 h.1, ihb ok.2 h.2, Bool.and_self]
  | inl a ih | inr a ih =>
    intro t ok h
    cases t <;> simp only [Val.hasTy, Bool.false_eq_true] at h
    simp only [Ty.ok, Bool.and_eq_true] at ok
    first | simp only [Val.like, ih ok.1 h] | simp only [Val.like, ih ok.2 h]
  | rows xs =>
    intro t ok h
    cases t <;> simp only [Val.hasTy, Bool.and_eq_true, List.all_eq_true, Bool.false_eq_true] at h
    simp only [Ty.ok, Ty.row, Bool.and_eq_true, bne_iff_ne] at ok
    exact Val.rows_like (.inl ok.1.2) fun x hx => (Elem.hasTy_iff.mp (h.2 x hx)).1
  | _ => intro t _ h; cases t <;> simp_all [Val.hasTy, Val.like]

/-- The defaults of these types have these types. -/
def Fine (ts : List Troth.Ty) : Prop := valsFit (ts.map Troth.Ty.default) ts = true

theorem Fine.append {ts us : List Troth.Ty} (h : Fine (ts ++ us)) : Fine ts ∧ Fine us := by
  rwa [Fine, List.map_append, valsFit_append (by simp), Bool.and_eq_true] at h

theorem empty_fit : ∀ {cs : List (List Int)} {ts : List Troth.Ty}, cs.length = ts.length → (∀ c ∈ cs, c = []) →
    valsFit (cs.map .arr) (ts.map column) = true
  | [], [], _, _ => rfl
  | c :: cs, t :: ts, h, hc => by
    obtain rfl := hc c (.head _)
    simp only [List.map_cons, valsFit, empty_fit (by simpa using h) fun c h => hc c (.tail _ h), Bool.and_true]
    cases t <;> simp [column, Troth.Val.hasTy]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h

theorem fit_short : ∀ {cs : List (List Int)} {ts : List Troth.Ty}, valsFit (cs.map .arr) (ts.map column) = true →
    ∀ c ∈ cs, c.length ≤ maxLen
  | [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _ => by simp [valsFit] at h
  | c :: cs, t :: ts, h, d, hd => by
    simp only [List.map_cons, valsFit, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · cases t <;> simp only [column, Troth.Val.hasTy, Bool.and_eq_true, decide_eq_true_eq] at h <;> exact h.1.1
    · exact fit_short h.2 d hd

/-- Each integer of each element is in its range, and so is each integer of each column. The columns of one side of a sum also have
elements for the other side, which are 0. -/
theorem cols_hasTy : ∀ {t : Ty} {xs : List Elem}, t.flat = true → t.zeroed = true → xs.length ≤ maxLen →
    (∀ x ∈ xs, x.hasTy t = true ∨ x = .unit) → valsFit ((cols t xs).map .arr) (t.leaves.map column) = true := by
  intro t
  induction t with
  | unit => intros; rfl
  | int lo hi =>
    intro xs _ hz hl hx
    simp only [cols, Ty.leaves, List.map_cons, List.map_nil, column, valsFit, Troth.Val.hasTy, List.length_map, hl, decide_true,
      Bool.true_and, Bool.and_true, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro x h
    rcases hx x h with h | rfl
    · cases x <;> simp_all [Elem.hasTy, Elem.toInt]
    · exact hz
  | pair a b iha ihb =>
    intro xs hf hz hl hx
    simp only [Ty.flat, Ty.zeroed, Bool.and_eq_true] at hf hz
    have : ∀ x ∈ xs, (x.fst.hasTy a = true ∨ x.fst = .unit) ∧ (x.snd.hasTy b = true ∨ x.snd = .unit) := by
      intro x h
      have := hx x h
      cases x <;> simp_all [Elem.hasTy, Elem.fst, Elem.snd]
    rw [cols, Ty.leaves, List.map_append, List.map_append, valsFit_append (by simp [cols_count, Ty.leaves_length]),
      iha hf.1 hz.1 (by simpa using hl) (by simpa using fun x h => (this x h).1),
      ihb hf.2 hz.2 (by simpa using hl) (by simpa using fun x h => (this x h).2)]
    rfl
  | sum a b iha ihb =>
    intro xs hf hz hl hx
    simp only [Ty.flat, Ty.zeroed, Bool.and_eq_true] at hf hz
    have : ∀ x ∈ xs, inRange 0 1 x.toInt = true ∧ (x.fst.hasTy a = true ∨ x.fst = .unit) ∧ (x.snd.hasTy b = true ∨ x.snd = .unit) := by
      intro x h
      have := hx x h
      cases x <;> simp_all [Elem.hasTy, Elem.fst, Elem.snd, Elem.toInt, inRange]
    rw [cols, Ty.leaves, List.map_cons, List.map_cons, valsFit, List.map_append, List.map_append,
      valsFit_append (by simp [cols_count, Ty.leaves_length]),
      iha hf.1 hz.1 (by simpa using hl) (by simpa using fun x h => (this x h).2.1),
      ihb hf.2 hz.2 (by simpa using hl) (by simpa using fun x h => (this x h).2.2)]
    simp only [column, Troth.Val.hasTy, List.length_map, hl, decide_true, Bool.true_and, Bool.and_true, List.all_eq_true,
      List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun x h => (this x h).1
  | _ => intro xs hf; simp [Ty.flat] at hf

theorem hasTy_cols : ∀ {t : Ty} {xs : List Elem}, (∀ x ∈ xs, x.like t = true ∨ x = .unit) →
    valsFit ((cols t xs).map .arr) (t.leaves.map column) = true → ∀ x ∈ xs, x.like t = true → x.hasTy t = true := by
  intro t
  induction t with
  | int lo hi =>
    intro xs _ h x hm hx
    simp only [cols, Ty.leaves, List.map_cons, List.map_nil, column, valsFit, Troth.Val.hasTy, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true] at h
    have h1 := h.2 _ (List.mem_map_of_mem hm)
    cases x <;> simp_all [Elem.like, Elem.hasTy, Elem.toInt]
  | pair a b iha ihb =>
    intro xs hx h x hm hl
    have : ∀ x ∈ xs, (x.fst.like a = true ∨ x.fst = .unit) ∧ (x.snd.like b = true ∨ x.snd = .unit) := by
      intro x h
      have := hx x h
      cases x <;> simp_all [Elem.like, Elem.fst, Elem.snd]
    rw [cols, Ty.leaves, List.map_append, List.map_append, valsFit_append (by simp [cols_count, Ty.leaves_length]),
      Bool.and_eq_true] at h
    have h1 := iha (by simpa using fun x h => (this x h).1) h.1 _ (List.mem_map_of_mem hm)
    have h2 := ihb (by simpa using fun x h => (this x h).2) h.2 _ (List.mem_map_of_mem hm)
    cases x <;> simp_all [Elem.like, Elem.hasTy, Elem.fst, Elem.snd]
  | sum a b iha ihb =>
    intro xs hx h x hm hl
    have : ∀ x ∈ xs, (x.fst.like a = true ∨ x.fst = .unit) ∧ (x.snd.like b = true ∨ x.snd = .unit) := by
      intro x h
      have := hx x h
      cases x <;> simp_all [Elem.like, Elem.fst, Elem.snd]
    rw [cols, Ty.leaves, List.map_cons, List.map_cons, valsFit, List.map_append, List.map_append,
      valsFit_append (by simp [cols_count, Ty.leaves_length]), Bool.and_eq_true, Bool.and_eq_true] at h
    have h1 := iha (by simpa using fun x h => (this x h).1) h.2.1 _ (List.mem_map_of_mem hm)
    have h2 := ihb (by simpa using fun x h => (this x h).2) h.2.2 _ (List.mem_map_of_mem hm)
    cases x <;> simp_all [Elem.like, Elem.hasTy, Elem.fst, Elem.snd]
  | _ => intro xs _ _ x _ hx; cases x <;> simp_all [Elem.like, Elem.hasTy]

theorem leaves_hasTy {v : Val} : ∀ {t : Ty}, v.like t = true → valsFit (v.leaves t) t.leaves = true →
    v.hasTy t = true := by
  induction v with
  | pair a b iha ihb =>
    intro t h h'
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [Val.leaves, Ty.leaves, valsFit_append (by rw [Val.width h.1, Ty.leaves_length]), Bool.and_eq_true] at h'
    simp only [Val.hasTy, iha h.1 h'.1, ihb h.2 h'.2, Bool.and_self]
  | inl a ih =>
    intro t h h'
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    rw [Val.leaves, Ty.leaves, valsFit, valsFit_append (by rw [Val.width h, Ty.leaves_length]), Bool.and_eq_true,
      Bool.and_eq_true] at h'
    exact ih h h'.2.1
  | inr a ih =>
    intro t h h'
    cases t <;> simp only [Val.like, Bool.false_eq_true] at h
    rw [Val.leaves, Ty.leaves, valsFit, valsFit_append (by simp [Ty.zeros]), Bool.and_eq_true, Bool.and_eq_true] at h'
    exact ih h h'.2.2
  | rows xs =>
    intro t h h'
    cases t with
    | rows t =>
      obtain ⟨_, he, hw, hx⟩ := Val.like_rows h
      cases he
      have hl : xs.length ≤ maxLen := by
        rcases hw with hw | rfl
        · have hc := cols_count (t := t) (xs := xs)
          cases hn : cols t xs with
          | nil => rw [hn] at hc; exact absurd hc.symm hw
          | cons c cs =>
            have hc : c ∈ cols t xs := by rw [hn]; exact .head _
            rw [← cols_length hc]
            exact fit_short h' c hc
        · exact Nat.zero_le _
      simp only [Val.hasTy, hl, decide_true, Bool.true_and, List.all_eq_true]
      exact fun x hm => hasTy_cols (fun x h => .inl (hx x h)) h' x hm (hx x hm)
    | _ => simp [Val.like] at h
  | _ => intro t h; cases t <;> simp_all [Val.hasTy, Val.like, Val.leaves, Ty.leaves, valsFit, Troth.Val.hasTy]

theorem hasTy_leaves {v : Val} : ∀ {t : Ty}, t.ok = true → Fine t.leaves → v.hasTy t = true → valsFit (v.leaves t) t.leaves = true := by
  induction v with
  | pair a b iha ihb =>
    intro t ok ht h
    cases t <;> simp only [Val.hasTy, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.ok, Bool.and_eq_true] at ok
    rw [Val.leaves, Ty.leaves, valsFit_append (by rw [Val.width (hasTy_like ok.1 h.1), Ty.leaves_length]),
      iha ok.1 ht.append.1 h.1, ihb ok.2 ht.append.2 h.2]
    rfl
  | inl a ih =>
    intro t ok ht h
    cases t <;> simp only [Val.hasTy, Bool.false_eq_true] at h
    simp only [Ty.ok, Bool.and_eq_true] at ok
    have ht := Fine.append (Fine.append (ts := [_]) ht).2
    rw [Val.leaves, Ty.leaves, valsFit, valsFit_append (by rw [Val.width (hasTy_like ok.1 h), Ty.leaves_length]),
      ih ok.1 ht.1 h, Ty.zeros, ht.2]
    rfl
  | inr a ih =>
    intro t ok ht h
    cases t <;> simp only [Val.hasTy, Bool.false_eq_true] at h
    simp only [Ty.ok, Bool.and_eq_true] at ok
    have ht := Fine.append (Fine.append (ts := [_]) ht).2
    rw [Val.leaves, Ty.leaves, valsFit, valsFit_append (by simp [Ty.zeros]), ih ok.2 ht.2 h, Ty.zeros, ht.1]
    rfl
  | rows xs =>
    intro t ok _ h
    cases t <;> simp only [Val.hasTy, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    simp only [Ty.ok, Ty.row, Bool.and_eq_true] at ok
    exact cols_hasTy ok.1.1 ok.2 h.1 fun x hx => .inl (h.2 x hx)
  | _ => intro t _ _ h; cases t <;> simp_all [Val.hasTy, Val.leaves, Ty.leaves, valsFit, Troth.Val.hasTy]

theorem argsFit_like : ∀ {vs : List Val} {ts : List Ty}, ts.all Ty.ok = true → argsFit vs ts = true →
    (tuple vs).like (tupleTy ts) = true
  | [], [], _, _ => rfl
  | v :: vs, t :: ts, ok, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp [tuple, tupleTy, Val.like, hasTy_like ok.1 h.1, argsFit_like ok.2 h.2]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [argsFit] at h

theorem argsFit_leaves : ∀ {vs : List Val} {ts : List Ty}, ts.all Ty.ok = true → Fine (ts.flatMap Ty.leaves) →
    argsFit vs ts = true → valsFit ((tuple vs).leaves (tupleTy ts)) (ts.flatMap Ty.leaves) = true
  | [], [], _, _, _ => rfl
  | v :: vs, t :: ts, ok, hf, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rw [List.flatMap_cons] at hf ⊢
    rw [tuple, tupleTy, Val.leaves, valsFit_append (by rw [Val.width (hasTy_like ok.1 h.1), Ty.leaves_length]),
      hasTy_leaves ok.1 hf.append.1 h.1, argsFit_leaves ok.2 hf.append.2 h.2]
    rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [argsFit] at h

theorem leaves_argsFit : ∀ {ts : List Ty} {v : Val}, v.like (tupleTy ts) = true →
    valsFit (v.leaves (tupleTy ts)) (ts.flatMap Ty.leaves) = true → argsFit v.comps ts = true
  | [], v, h, _ => by obtain rfl := Val.like_unit h; rfl
  | t :: ts, v, h, h' => by
    obtain ⟨a, b, rfl, ha, hb⟩ := Val.like_pair h
    rw [List.flatMap_cons, tupleTy, Val.leaves, valsFit_append (by rw [Val.width ha, Ty.leaves_length]),
      Bool.and_eq_true] at h'
    simp only [Val.comps, argsFit, leaves_hasTy ha h'.1, leaves_argsFit hb h'.2, Bool.and_self]

/-! ## Functions -/

theorem zip_names {xs : List Var} {ts : List Troth.Ty} (h : xs.length = ts.length) :
    names (xs.zip ts) = xs ∧ tys (xs.zip ts) = ts :=
  ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩

/-- What `Fn.lower` gives, piece by piece. -/
structure Fn.Lowered (S : Prog) (f : Fn) (g : Troth.Fn) : Prop where
  types : f.params.all Ty.ok = true
  params : names g.params = List.range' 0 (widths f.params) ∧ tys g.params = f.params.flatMap Ty.leaves
  rets : names g.rets = List.range' (widths f.params) f.rets.length ∧ tys g.rets = f.rets
  locals : ∃ decls, g.locals = (List.range' (widths f.params + f.rets.length) (widths (f.params ++ f.locals))).zip
    ((f.params ++ f.locals).flatMap Ty.leaves) ++ decls
  req : ∃ q, f.req.form f.scope = some q ∧ g.req = conj ((tupleTy f.params).evens (List.range' 0 (widths f.params))) q
  ens : ∃ q, f.ens.form (f.scopeAfter (widths f.params)) = some q ∧
    g.ens = conj ((Ty.pair f.ret (tupleTy f.refs)).evens (List.range' (widths f.params) f.rets.length)) q
  dec : f.dec.isSome = g.dec.isSome
  body : ∃ C : Ctx, C.P = S ∧ C.Γ = f.params ++ f.locals ∧ C.base = widths f.params + f.rets.length ∧ C.ret = f.ret ∧
    C.outs = .vars f.vals f.refs.length ∧ C.scope = { vars := valsFrom C.base C.Γ, old := valsFrom 0 f.params } ∧
    ∃ copy s es ys t m m', operand C f.body (f.body.lower C 0) m = some (s, es, t, m') ∧ m.next = C.limit ∧
      C.outs.slots C = some (ys, tupleTy f.refs) ∧ t.like f.ret = true ∧
      assigns 0 (List.range' C.base (widths f.params)) ((List.range' 0 (widths f.params)).map .var) = some copy ∧
      g.body = copy.then (s.then (.ret (f.body.label 0) (es ++ ys.map .var)))

theorem Fn.lower_spec {S : Prog} {f : Fn} {g : Troth.Fn} (h : f.lower S = some g) : f.Lowered S g := by
  unfold Fn.lower at h
  split at h <;> try simp only [reduceCtorEq] at h
  next ht =>
  simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
  simp only [List.all_append, Bool.and_eq_true] at ht
  obtain ⟨⟨s, es, t, m⟩, h1, ⟨ys, to⟩, hy, ⟨hl, rfl⟩, copy, h2, req, h3, ens, h4, dec, h5, rfl⟩ := h
  refine ⟨ht.1.1, zip_names (by rw [List.length_range', flat_length]), zip_names List.length_range', ⟨_, rfl⟩, ⟨_, h3, rfl⟩,
    ⟨_, h4, rfl⟩, ?_, ?_⟩
  · cases hd : f.dec with
    | none => simp only [hd, optional, Option.some.injEq] at h5; subst h5; rfl
    | some d =>
      simp only [hd, optional, Option.map_eq_some_iff] at h5
      obtain ⟨_, _, rfl⟩ := h5
      rfl
  · exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, copy, s, es, ys, t, _, m, h1, rfl, hy, hl, h2, rfl⟩

theorem Fn.entry_reads {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P) {v : Val}
    (hv : v.like (tupleTy f.params) = true) :
    reads (g.entry (v.leaves (tupleTy f.params))) (List.range' 0 (widths f.params)) = v.leaves (tupleTy f.params) ∧
    reads (g.entry (v.leaves (tupleTy f.params))) (List.range' (widths f.params + f.rets.length) (widths (f.params ++ f.locals))) =
      ((f.params ++ f.locals).flatMap Ty.leaves).map Troth.Ty.default := by
  have hp : g.params.map (·.1) = List.range' 0 (widths f.params) := L.params.1
  obtain ⟨decls, hg⟩ := L.locals
  have hw := tuple_width hv
  unfold Troth.Fn.entry
  rw [hp]
  constructor
  · exact reads_setMany (distinct_range' _ _) (by simp [hw])
  · rw [reads_setMany_of_not_mem (by simp only [List.mem_range'_1]; omega)]
    have hz := zip_names (xs := List.range' (widths f.params + f.rets.length) (widths (f.params ++ f.locals)))
      (ts := (f.params ++ f.locals).flatMap Ty.leaves) (by rw [List.length_range', flat_length])
    have hn := ok.names
    simp only [Troth.Fn.env, names, List.map_append, hg] at hn
    have hn := (distinct_append hn).2
    rw [hg]
    simp only [List.map_append]
    simp only [names, tys] at hz
    rw [hz.1] at hn ⊢
    rw [setMany_append (by rw [List.length_range', List.length_map, List.length_zip, List.length_range', flat_length,
      Nat.min_self]), reads_setMany_of_not_mem fun y hy hy' => distinct_disjoint hn y hy' hy]
    have hd : ∀ zs : List (Var × Troth.Ty), zs.map (·.2.default) = (zs.map (·.2)).map Troth.Ty.default := by simp
    rw [hd, hz.2]
    exact reads_setMany (distinct_range' _ _) (by rw [List.length_range', List.length_map, flat_length])

/-- The body has a copy of every parameter, and core only allows types for it that have the default value. -/
theorem Fn.params_fine {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P) :
    Fine (f.params.flatMap Ty.leaves) := by
  obtain ⟨decls, hg⟩ := L.locals
  have hz := zip_names (xs := List.range' (widths f.params + f.rets.length) (widths (f.params ++ f.locals)))
    (ts := (f.params ++ f.locals).flatMap Ty.leaves) (by rw [List.length_range', flat_length])
  have h := valsFit_defaults fun d hd => ok.defaults d (by rw [hg]; exact List.mem_append_left _ hd)
  have he : ∀ zs : TyEnv, zs.map (·.2.default) = (tys zs).map Troth.Ty.default := by simp [tys]
  rw [he, hz.2, List.flatMap_append] at h
  exact (Fine.append h).1

theorem judge_false {args : List Val} {p : Spec} {env : Env} (h : judge audit args p env = false) :
    audit = true ∧ ¬ p.holds { vars := env, old := args } := by
  simp only [judge, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  exact ⟨h.1, by simp [Spec.holds, h.2]⟩

/-- A contract in the body of a function that was called with `v` says the same in core. -/
theorem judge_core {C : Ctx} {ts : List Ty} (hC : C.scope = { vars := valsFrom C.base C.Γ, old := valsFrom 0 ts })
    {v : Val} (hv : v.like (tupleTy ts) = true) (he : reads E (List.range' 0 (widths ts)) = v.leaves (tupleTy ts))
    (hb : widths ts ≤ C.base) {p : Spec} {q : Form} {env : Env} {σ : Store} (hp : p.form C.scope = some q)
    (rel : C.Rel E env σ) (h : judge audit v.comps p env = false) : audit = true ∧ ¬ q.holds σ := by
  obtain ⟨h1, h2⟩ := judge_false h
  refine ⟨h1, fun hq => h2 ?_⟩
  rw [hC] at hp
  refine (Spec.form_eval hp ⟨fun x w hw ρ => ?_, fun x w hw ρ => valsFrom_is hv ?_ hw ρ, by simp, rfl, ⟨[], rfl⟩, by simp⟩).mp hq
  · obtain ⟨t, ht, rfl⟩ := valsFrom_get hw
    obtain ⟨h3, h4⟩ := rel.var x t ht
    exact ofVars_is h3 h4 ρ
  · rw [← he]
    refine List.map_congr_left fun (y : Nat) hy => rel.entry y ?_
    simp only [List.mem_range'_1] at hy
    omega

theorem Fn.pre_core {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P)
    {args : List Val} (ha : (tuple args).like (tupleTy f.params) = true) :
    g.req.holds (g.entry ((tuple args).leaves (tupleTy f.params))) ↔ f.pre args := by
  have he := (Fn.entry_reads L ok ha).1
  have hv : ∀ x (w : LVal), (valsFrom 0 f.params)[x]? = some w →
      ∀ ρ, w.Is (g.entry ((tuple args).leaves (tupleTy f.params))).get ρ (Env.get args x) := by
    intro x w hw ρ
    have := valsFrom_is ha he hw ρ
    rwa [comps_tuple] at this
  obtain ⟨q, h1, h2⟩ := L.req
  rw [h2, conj_holds, and_iff_right (evens_hold (.inr ⟨_, ha, he⟩))]
  exact Spec.form_eval h1 ⟨hv, hv, by simp [Fn.scope], rfl, ⟨[], rfl⟩, by simp [Fn.scope]⟩

theorem Fn.post_core {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P)
    {args : List Val} (ha : (tuple args).like (tupleTy f.params) = true) {w : Val} (hw : w.like f.ret = true)
    {outs : List Val} (ho : (tuple outs).like (tupleTy f.refs) = true) :
    g.post ((tuple args).leaves (tupleTy f.params)) (f.leaves w outs) ↔ f.post args w outs := by
  have he := (Fn.entry_reads L ok ha).1
  have hl : f.rets.length = f.ret.width + widths f.refs := by
    rw [Fn.rets, List.length_append, Ty.leaves_length, flat_length]
  have hd : ∀ y : Nat, y ∈ List.range' 0 (widths f.params) → y ∉ List.range' (widths f.params) f.rets.length := by
    simp only [List.mem_range'_1]; omega
  unfold Troth.Fn.post
  rw [L.rets.1]
  -- What the variables hold after the return.
  have hr : reads ((g.entry ((tuple args).leaves (tupleTy f.params))).setMany
      (List.range' (widths f.params) f.rets.length) (f.leaves w outs)) (List.range' (widths f.params) f.rets.length) = f.leaves w outs :=
    reads_setMany (distinct_range' _ _) (by
      rw [List.length_range', hl, Fn.leaves, List.length_append, Val.width hw, tuple_width ho])
  have hv : ∀ x (u : LVal), (valsFrom 0 f.params)[x]? = some u → ∀ ρ,
      u.Is ((g.entry ((tuple args).leaves (tupleTy f.params))).setMany (List.range' (widths f.params) f.rets.length) (f.leaves w outs)).get ρ
        (Env.get args x) := by
    intro x u hu ρ
    have := valsFrom_is ha ((reads_setMany_of_not_mem (vs := f.leaves w outs) hd).trans he) hu ρ
    rwa [comps_tuple] at this
  generalize (g.entry ((tuple args).leaves (tupleTy f.params))).setMany _ _ = σ at hr hv
  have hr' := hr
  rw [hl] at hr
  obtain ⟨r1, r2⟩ := reads_pair hr (Val.width hw)
  obtain ⟨q, h1, h2⟩ := L.ens
  rw [h2, conj_holds, and_iff_right (evens_hold (.inr ⟨.pair w (tuple outs), by simp only [Val.like, hw, ho, Bool.and_self], hr'⟩))]
  refine Spec.form_eval h1 ⟨?_, hv, ?_, rfl, ⟨[], rfl⟩, by simp [Fn.scopeAfter]⟩
  · intro x u hu ρ
    have hk : ((valsFrom 0 f.params).take f.vals).length = (args.take f.vals).length := by
      rw [List.length_take, List.length_take, valsFrom_length, ← tuple_length ha, comps_tuple]
    simp only [Fn.scopeAfter] at hu
    simp only [Env.get, List.getD_eq_getElem?_getD]
    by_cases hx : x < (args.take f.vals).length
    · have hx' : x < f.vals := by rw [List.length_take] at hx; omega
      rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hx'] at hu
      have := hv x u hu ρ
      rwa [Env.get, List.getD_eq_getElem?_getD, ← List.getElem?_take_of_lt hx', ← List.getElem?_append_left hx] at this
    · rw [List.getElem?_append_right (by omega), hk] at hu
      have := valsFrom_is ho r2 hu ρ
      rwa [comps_tuple, Env.get, List.getD_eq_getElem?_getD, ← List.getElem?_append_right (by omega)] at this
  · intro u hu ρ
    simp only [Fn.scopeAfter, Option.some.injEq] at hu
    subst hu
    exact ofVars_is hw r1 ρ

theorem Place.vars_read (env : Env) : ∀ n x, (Place.vars x n).read env = tuple ((List.range' x n).map env.get)
  | 0, _ => rfl
  | n + 1, x => by rw [Place.vars, Place.read, Place.vars_read env n, List.range'_succ]; rfl

/-- The body of a function in core does what the body does, up to the return. -/
theorem Fn.lower_run {S : Prog} {P : Troth.Prog} {n : Nat} (calls : CallOk audit S P (runWith audit S n) n) {f : Fn} {g : Troth.Fn}
    (L : f.Lowered S g) (ok : g.Ok P) {v : Val} (hv : v.like (tupleTy f.params) = true) (k : Kont) :
    match f.body.run (runWith audit S n) (judge audit v.comps) n (f.entry v.comps) with
    | .ok w env | .ret w env => (w.like f.ret = true ∧ (tuple (f.finals env)).like (tupleTy f.refs) = true) ∧
      Reaches P (.run g.body k (g.entry (v.leaves (tupleTy f.params)))) (unwind (f.leaves w (f.finals env)) k)
    | .fault e => Reaches P (.run g.body k (g.entry (v.leaves (tupleTy f.params)))) (.fault e)
    | .broken => audit = true ∧ Breaks P (.run g.body k (g.entry (v.leaves (tupleTy f.params))))
    | .timeout => Runs P n (.run g.body k (g.entry (v.leaves (tupleTy f.params)))) := by
  obtain ⟨C, hS, hΓ, hb, hr, ho, hC, copy, s, es, ys, t, m, m', h1, hm, hp, hl, h2, hbody⟩ := L.body
  obtain ⟨e1, e2⟩ := Fn.entry_reads L ok hv
  have hw := tuple_width hv
  subst hS
  -- After the copies, the variables of the body hold the arguments and the defaults.
  have rel : C.Rel (g.entry (v.leaves (tupleTy f.params))) (f.entry v.comps) ((g.entry (v.leaves (tupleTy f.params))).setMany (List.range' C.base (widths f.params)) (v.leaves (tupleTy f.params))) := by
    obtain ⟨d1, d2⟩ := defaults_tuple f.locals
    obtain ⟨u, u1, u2, u3⟩ := tuple_append hv d1
    rw [comps_tuple] at u1
    have hu : reads ((g.entry (v.leaves (tupleTy f.params))).setMany (List.range' C.base (widths f.params)) (v.leaves (tupleTy f.params)))
        (List.range' C.base (widths C.Γ)) = u.leaves (tupleTy (f.params ++ f.locals)) := by
      rw [← hb, widths_append, List.flatMap_append, List.map_append] at e2
      have e3 := (reads_pair e2 (by rw [List.length_map, flat_length])).2
      rw [hΓ, widths_append, ← List.range'_append_1, reads_append, u3, d2, ← e3,
        reads_setMany (distinct_range' _ _) (by simp [hw]), reads_setMany_of_not_mem]
      simp only [List.mem_range'_1]
      omega
    have he : f.entry v.comps = u.comps := u1.symm
    refine ⟨by rw [he, tuple_length u2, hΓ], fun x t hx => ?_, fun y hy => ?_⟩
    case refine_2 => exact Store.get_setMany_of_not_mem (by simp only [List.mem_range'_1]; omega)
    rw [he]
    rw [← hΓ] at u2 hu
    exact tuple_slots u2 hu hx
  have r2 := (operand_run (P := P) (n := n) (Exp.lower_run calls (fun hp rel => judge_core hC hv e1 (by omega) hp rel) f.body 0) h1 (Nat.le_of_eq hm.symm)).2
    (f := fun w env => .ret w env) (R := fun _ _ _ => False) (u := .ret (f.body.label 0) (es ++ ys.map .var)) rel
    (fun w env' σ' w1 w2 w3 _ k => by
      obtain ⟨rs, h3, h4⟩ := Ctx.returns hp w1 (hr ▸ hl) w2 w3
      exact ⟨rs, h3, .step (by simp only [Troth.step, h4]) .refl⟩)
    (fun σ' e _ he k => .step (by simp only [Troth.step, evalArgs_error he]) .refl)
  have r1 : Sim audit P C.Returns n (.ok .unit (f.entry v.comps))
      (fun _ env σ => env = f.entry v.comps ∧
        σ = (g.entry (v.leaves (tupleTy f.params))).setMany (List.range' C.base (widths f.params)) (v.leaves (tupleTy f.params))) copy (g.entry (v.leaves (tupleTy f.params))) :=
    fun k => ⟨_, ⟨rfl, rfl⟩, (assigns_run h2).1 _ (by rw [evalArgs_vars, e1]) k⟩
  have r := r1.then (f := fun _ env => (f.body.run (runWith audit C.P n) (judge audit v.comps) n env).andThen fun w env => .ret w env)
    (R := fun _ _ _ => False) (t := s.then (.ret (f.body.label 0) (es ++ ys.map .var))) (by rintro _ _ _ ⟨rfl, rfl⟩; exact r2) k
  have fin : ∀ {w env rs}, C.Returns w env rs →
      (w.like f.ret = true ∧ (tuple (f.finals env)).like (tupleTy f.refs) = true) ∧ rs = f.leaves w (f.finals env) := by
    rintro w env _ ⟨ys', t', h3, h4, h5, rfl⟩
    rw [hp] at h3
    cases h3
    rw [ho, Place.vars_read] at h5
    rw [hr] at h4
    exact ⟨⟨h4, h5⟩, by rw [ho, Place.vars_read, hr]; rfl⟩
  rw [hbody]
  simp only [Out.andThen] at r
  cases ho : f.body.run (runWith audit C.P n) (judge audit v.comps) n (f.entry v.comps) with
  | ok w env | ret w env =>
    rw [ho] at r
    obtain ⟨rs, h3, h4⟩ := r
    obtain ⟨h5, rfl⟩ := fin h3
    exact ⟨h5, h4⟩
  | fault e => rw [ho] at r; exact r
  | broken => rw [ho] at r; exact r
  | timeout => rw [ho] at r; exact r

theorem mapM_get {α β : Type} {g : α → Option β} : ∀ {xs : List α} {ys : List β}, xs.mapM g = some ys →
    ∀ {i : Nat} {a : α}, xs[i]? = some a → ∃ b, ys[i]? = some b ∧ g a = some b
  | [], _, _, i, a, h => by simp at h
  | x :: xs, ys, h, i, a, hi => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y, hy, zs, hz, rfl⟩ := h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨y, rfl, hy⟩
    | succ i => exact mapM_get hz (by simpa using hi)

/-- The lowered function at the same position. -/
theorem Prog.lower_get {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) {i : Nat} {f : Fn}
    (hf : S[i]? = some f) : ∃ g, P[i]? = some g ∧ g ∈ P ∧ f.Lowered S g ∧ g.Ok P := by
  obtain ⟨g, h1, h2⟩ := mapM_get h hf
  have hg := List.mem_of_getElem? h1
  exact ⟨g, h1, hg, Fn.lower_spec h2, Troth.Fn.ok_iff (List.all_eq_true.mp ok g hg)⟩

theorem admits_iff {f : Fn} {args : List Val} : f.admits true args = true ↔ argsFit args f.params = true ∧ f.pre args := by
  simp [Fn.admits, Fn.pre, Spec.holds]

theorem approves_iff {f : Fn} {args : List Val} {v : Val} {outs : List Val} :
    f.approves true args v outs = true ↔ v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧ f.post args v outs := by
  simp [Fn.approves, Fn.post, Spec.holds, and_assoc]

/-- What the body of a verified function returns. -/
theorem Fn.result_ok {S : Prog} {P : Troth.Prog} (hP : P.ok = true) (hV : ∀ g ∈ P, g.verified P) {f : Fn} {g : Troth.Fn}
    (hg : g ∈ P) (L : f.Lowered S g) (ok : g.Ok P) {args : List Val} (ha : argsFit args f.params = true)
    (hreq : f.pre args) {w : Val} (hw : w.like f.ret = true) {outs : List Val} (ho : (tuple outs).like (tupleTy f.refs) = true)
    (hr : Reaches P (.run g.body .stop (g.entry ((tuple args).leaves (tupleTy f.params)))) (unwind (f.leaves w outs) .stop)) :
    w.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧ f.post args w outs := by
  obtain ⟨m, hm⟩ := hr
  have a1 := argsFit_like L.types ha
  have := wp_safe hP hV hg (by rw [L.params.2]; exact argsFit_leaves L.types (Fn.params_fine L ok) ha)
    ((Fn.pre_core L ok a1).mpr hreq) m
  rw [Troth.Fn.start, hm] at this
  simp only [unwind] at this
  obtain ⟨h1, h2⟩ := this
  rw [L.rets.2, Fn.leaves, Fn.rets, valsFit_append (by rw [Val.width hw, Ty.leaves_length]), Bool.and_eq_true] at h1
  exact ⟨leaves_hasTy hw h1.1, comps_tuple outs ▸ leaves_argsFit ho h1.2, (Fn.post_core L ok a1 hw ho).mp h2⟩

theorem calls_ok {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true)
    (hV : audit = true → ∀ g ∈ P, g.verified P) : ∀ n, CallOk audit S P (runWith audit S n) n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => Runs.zero
  | n + 1 => by
    intro i f v hf hv
    obtain ⟨g, h1, hmem, L, hg⟩ := Prog.lower_get h ok hf
    have r := Fn.lower_run (calls_ok h ok hV n) L hg hv
    have hc := tuple_comps hv
    have hl : (v.leaves (tupleTy f.params)).length = g.params.length := by
      have := congrArg List.length L.params.1
      simp only [names, List.length_map, List.length_range'] at this
      rw [this, tuple_width hv]
    have enter : ∀ l xs es σ k, evalArgs σ es = .ok (v.leaves (tupleTy f.params)) →
        Troth.step P (.run (.call l xs i es) k σ) = .run g.body (.frame xs σ k) (g.entry (v.leaves (tupleTy f.params))) := by
      intro l xs es σ k he
      simp only [Troth.step, he, h1, hl, ite_true]
    simp only [runWith, hf]
    cases hj : f.admits audit v.comps
    · cases audit
      · simp [Fn.admits] at hj
      refine ⟨rfl, fun l xs es σ k he => ⟨_, .refl, _, g, he, h1, fun ⟨h2, h3⟩ => ?_⟩⟩
      rw [L.params.2] at h2
      rw [← hc] at h3
      rw [admits_iff.mpr ⟨leaves_argsFit hv h2, (Fn.pre_core L hg (by rw [hc]; exact hv)).mp h3⟩] at hj
      simp at hj
    simp only [ite_true]
    cases ho : f.body.run (runWith audit S n) (judge audit v.comps) n (f.entry v.comps) with
    | ok w env | ret w env =>
      rw [ho] at r
      have ha : f.approves audit v.comps w (f.finals env) = true := by
        cases audit
        · rfl
        have := admits_iff.mp hj
        exact approves_iff.mpr (Fn.result_ok ok (hV rfl) hmem L hg this.1 this.2 (r .stop).1.1 (r .stop).1.2
          (by rw [hc]; exact (r .stop).2))
      simp only [Out.toEnd, End.only, ha, ite_true]
      refine ⟨(r .stop).1, fun l xs es σ k he hx => .step (enter l xs es σ k he) ?_⟩
      have := (r (.frame xs σ k)).2
      simpa only [unwind, hx, ite_true] using this
    | fault e => rw [ho] at r; exact fun l xs es σ k he => .step (enter l xs es σ k he) (r _)
    | broken => rw [ho] at r; exact ⟨(r .stop).1, fun l xs es σ k he => (r _).2.step (enter l xs es σ k he)⟩
    | timeout => rw [ho] at r; exact fun l xs es σ k he => Runs.step (enter l xs es σ k he) (r _)

/-! ## The theorems -/

/-- What `trothck check` decides about a source program. -/
def Prog.check (S : Prog) (cs : List Cert) : Bool :=
  match S.lower with
  | some P => P.check cs
  | none => false

theorem runFn_succ {S : Prog} {i : Nat} {f : Fn} (hf : S[i]? = some f) {n : Nat} {args : List Val} :
    runFn S (n + 1) i args = (f.body.run (runFn S n) (judge false args) n (f.entry args)).toEnd f := by
  simp only [runFn, runWith, hf, show f.admits false args = true from rfl, ite_true]
  cases (f.body.run (runWith false S n) (judge false args) n (f.entry args)).toEnd f <;> rfl

/-- **The lowering keeps every outcome**, also of programs that nobody has verified. A result has its type, so its
leaves determine it, and no run is stuck. A run that is still going when the fuel is used up is also still going in core,
after at least as many steps. -/
theorem source_run {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) {i : Nat} {f : Fn}
    (hf : S[i]? = some f) {args : List Val} (ha : argsFit args f.params = true) (n : Nat) :
    ∃ g, P[i]? = some g ∧
      match runFn S (n + 1) i args with
      | .done v outs => v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧
          ∃ m, runN P m (g.start ((tuple args).leaves (tupleTy f.params))) = .done (f.leaves v outs)
      | .fault e => e ≠ .stuck ∧ ∃ m, runN P m (g.start ((tuple args).leaves (tupleTy f.params))) = .fault e
      | .broken => False
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start ((tuple args).leaves (tupleTy f.params))) = .run s k σ := by
  obtain ⟨g, hg, hm, L, hok⟩ := Prog.lower_get h ok hf
  refine ⟨g, hg, ?_⟩
  have safe := type_safety ok hm (vs := (tuple args).leaves (tupleTy f.params))
    (by rw [L.params.2]; exact argsFit_leaves L.types (Fn.params_fine L hok) ha)
  have typed : ∀ {w : Val} {outs : List Val}, w.like f.ret = true → (tuple outs).like (tupleTy f.refs) = true →
      Reaches P (.run g.body .stop (g.entry ((tuple args).leaves (tupleTy f.params)))) (unwind (f.leaves w outs) .stop) →
      w.hasTy f.ret = true ∧ argsFit outs f.refs = true := by
    rintro w outs hw ho ⟨m, hm⟩
    have := safe m
    rw [Troth.Fn.start, hm] at this
    simp only [unwind] at this
    rw [L.rets.2, Fn.leaves, Fn.rets, valsFit_append (by rw [Val.width hw, Ty.leaves_length]), Bool.and_eq_true] at this
    exact ⟨leaves_hasTy hw this.1, comps_tuple outs ▸ leaves_argsFit ho this.2⟩
  have r := Fn.lower_run (calls_ok (audit := false) h ok (by simp) n) L hok (argsFit_like L.types ha) .stop
  rw [comps_tuple] at r
  rw [runFn_succ hf]
  cases ho : f.body.run (runWith false S n) (judge false args) n (f.entry args) <;> rw [ho] at r
  · exact ⟨(typed r.1.1 r.1.2 r.2).1, (typed r.1.1 r.1.2 r.2).2, r.2⟩
  · exact ⟨(typed r.1.1 r.1.2 r.2).1, (typed r.1.1 r.1.2 r.2).2, r.2⟩
  · obtain ⟨m, hm⟩ := r
    have := safe m
    rw [Troth.Fn.start, hm] at this
    exact ⟨this, m, hm⟩
  · exact Bool.noConfusion r.1
  · exact r

/-- `source_sound`, also for audited runs. -/
theorem audited_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) (n : Nat) :
    match runWith audit S n i args with
    | .done v outs => v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧ f.post args v outs
    | .fault _ => False
    | .broken => False
    | .timeout => True := by
  simp only [Prog.check] at h
  split at h <;> try simp only [Bool.false_eq_true] at h
  next P hP =>
  obtain ⟨ok, hV⟩ := Troth.Prog.check_sound h
  obtain ⟨g, _, hg, L, hok⟩ := Prog.lower_get hP ok hf
  have a1 := argsFit_like L.types ha
  have a2 := argsFit_leaves L.types (Fn.params_fine L hok) ha
  have claims := verified_claims h hg (vs := ((tuple args).leaves (tupleTy f.params))) (by rw [L.params.2]; exact a2)
    ((Fn.pre_core L hok a1).mpr hreq)
  have core := verified_sound h hg (vs := ((tuple args).leaves (tupleTy f.params))) (by rw [L.params.2]; exact a2)
    ((Fn.pre_core L hok a1).mpr hreq)
  cases n with
  | zero => trivial
  | succ n =>
    have r := Fn.lower_run (calls_ok (audit := audit) hP ok (fun _ => hV) n) L hok a1 .stop
    rw [comps_tuple] at r
    simp only [runWith, hf]
    have hj : f.admits audit args = true := by
      cases audit
      · rfl
      · exact admits_iff.mpr ⟨ha, hreq⟩
    simp only [hj, ite_true]
    cases ho : f.body.run (runWith audit S n) (judge audit args) n (f.entry args) with
    | ok w env | ret w env =>
      rw [ho] at r
      have fin := Fn.result_ok ok hV hg L hok ha hreq r.1.1 r.1.2 r.2
      have ha : f.approves audit args w (f.finals env) = true := by
        cases audit
        · rfl
        · exact approves_iff.mpr fin
      simp only [Out.toEnd, End.only, ha, ite_true]
      exact fin
    | fault e =>
      rw [ho] at r
      obtain ⟨m, hm⟩ := r
      have := core m
      rw [Troth.Fn.start, hm] at this
      exact this
    | broken =>
      rw [ho] at r
      obtain ⟨_, _, ⟨m, rfl⟩, hb⟩ := r
      exact claims m hb
    | timeout => trivial

/-- **Soundness for source programs** (partial correctness). If the checker accepts the certificates for `S`, then no
call of a function with arguments of the right types that satisfy `requires` faults, whatever the fuel, and if it
returns, the result and the final values of the `&mut` parameters have the right types and satisfy `ensures`. -/
theorem source_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) (n : Nat) :
    match runFn S n i args with
    | .done v outs => v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧ f.post args v outs
    | .fault _ => False
    | .broken => False
    | .timeout => True :=
  audited_sound h hf ha hreq n

/-- **Contracts inside of source functions.** If the checker accepts, then an audit of such a call finds nothing: it is
never `broken`, and it does what the program does. So every contract that the program comes to is true: what a function
requires when it is called, what it ensures when it returns, every `prove`, and the invariant of a loop whenever its
condition is evaluated. -/
theorem source_claims {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) (n : Nat) :
    runWith true S n i args ≠ .broken ∧ runWith true S n i args = runFn S n i args := by
  have h1 : runWith true S n i args ≠ .broken := by
    intro h2
    have := audited_sound (audit := true) h hf ha hreq n
    rw [h2] at this
    exact this
  exact ⟨h1, ((audit_run n i args).resolve_left h1).symm⟩

/-- **Total correctness for source programs.** If the checker accepts and `f` has a measure, then every such call
returns, given enough fuel, with a result and final values that satisfy `ensures`. -/
theorem source_total {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hd : f.dec.isSome = true) {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) :
    ∃ n v outs, runFn S n i args = .done v outs ∧ v.hasTy f.ret = true ∧ argsFit outs f.refs = true ∧
      f.post args v outs := by
  have part := source_sound h hf ha hreq
  simp only [Prog.check] at h
  split at h <;> try simp only [Bool.false_eq_true] at h
  next P hP =>
  have ok := (Troth.Prog.check_sound h).1
  obtain ⟨g, _, hg, L, hok⟩ := Prog.lower_get hP ok hf
  have a1 := argsFit_like L.types ha
  have a2 := argsFit_leaves L.types (Fn.params_fine L hok) ha
  obtain ⟨n, rs, hn, _, _⟩ := verified_total h hg (by rw [← L.dec]; exact hd) (vs := ((tuple args).leaves (tupleTy f.params)))
    (by rw [L.params.2]; exact a2) ((Fn.pre_core L hok a1).mpr hreq)
  have part := part (n + 1)
  refine ⟨n + 1, ?_⟩
  cases ho : runFn S (n + 1) i args with
  | done v outs => rw [ho] at part; exact ⟨v, outs, rfl, part⟩
  | fault e | broken => rw [ho] at part; exact part.elim
  | timeout =>
    have r := Fn.lower_run (calls_ok (audit := false) hP ok (by simp) n) L hok a1 .stop
    rw [comps_tuple] at r
    rw [runFn_succ hf] at ho
    cases hb : f.body.run (runWith false S n) (judge false args) n (f.entry args) <;> rw [hb] at ho r <;>
      simp only [Out.toEnd, reduceCtorEq] at ho
    exact absurd r (Runs.done hn)

end Troth.Src
