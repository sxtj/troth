import Troth.LowerRun
import Troth.Check

/-!
# The lowering keeps the meaning

`Exp.lower_run` is the simulation for expressions and `Fn.lower_run` the one for functions. Together with
`verified_sound` and `verified_total` they give `source_sound` and `source_total`: what `trothck` accepts is
true of the source program.
-/

namespace Troth.Src

theorem direct_run {C : Ctx} {P : Troth.Prog} {n : Nat} {call : Nat → List Val → End} {e : Exp} {l : Nat} {t : Ty}
    {xs : List Var} {s : Stmt} (h : (do if (← e.ty C).like t then (← e.code C).assign l xs else none) = some s) :
    ∀ {env : Env} {σ : Store}, C.Rel env σ →
      (∃ v, e.run call n env = .ok v env ∧ v.like t = true ∧
        ∀ k, Reaches P (.run s k σ) (.run .skip k (σ.setMany xs v.leaves))) ∨
      ∃ f, e.run call n env = .fault f ∧ ∀ k, Reaches P (.run s k σ) (.fault f) := by
  simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
  obtain ⟨t', ht, hl, c, hc, h⟩ := h
  intro env σ rel
  rcases (Exp.code_run rel call n e hc ht).2 with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
  · exact .inl ⟨v, h1, Val.like_like h2 hl, (Code.assign_run h).1 _ h3⟩
  · exact .inr ⟨f, h1, (Code.assign_run h).2 _ h3⟩

theorem Dest.mono {C : Ctx} {t : Ty} {xs : List Var} {m m' : Nat} (D : Dest C t xs m) (h : m ≤ m') : Dest C t xs m' :=
  ⟨D.distinct, D.length, fun x hx => ⟨(D.range x hx).1, Nat.lt_of_lt_of_le (D.range x hx).2 h⟩⟩

theorem Keeps.then {C : Ctx} {m m' : Nat} {xs : List Var} {σ₁ σ₂ σ₃ : Store} (h : Keeps C m [] σ₁ σ₂)
    (h' : Keeps C m' xs σ₂ σ₃) (hm : m ≤ m') : Keeps C m xs σ₁ σ₃ := by
  simpa using h.trans h' hm

theorem Done.before {C : Ctx} {t : Ty} {xs : List Var} {m m' : Nat} {σ σ' σ'' : Store} {v : Val} {env : Env}
    (h : Done C t xs m' σ' v env σ'') (K : Keeps C m [] σ σ') (hm : m ≤ m') : Done C t xs m σ v env σ'' :=
  ⟨h.1, h.2.1, h.2.2.1, K.then h.2.2.2 hm⟩

variable {C : Ctx} {P : Troth.Prog} {n : Nat} {call : Nat → List Val → End}

theorem Exp.lower_run (calls : CallOk C.P P call n) :
    ∀ (e : Exp) (l : Nat), Low.Ok C P n (e.run call n) (e.lower C l) := by
  have direct : ∀ {e : Exp} {l : Nat} {t : Ty} {xs : List Var} {m : Nat} {s : Stmt},
      (do if (← e.ty C).like t then (← e.code C).assign l xs else none) = some s → Dest C t xs m →
      ∀ {env : Env} {σ : Store}, C.Rel env σ → Sim P C.ret n (e.run call n env) (Done C t xs m σ) s σ := by
    intro e l t xs m s h D env σ rel k
    rcases direct_run (P := P) (n := n) (call := call) h rel with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩ <;> rw [h1]
    · exact ⟨_, Done.of_setMany D h2 rel (fun _ _ _ _ => rfl) (fun _ => rfl), h3 k⟩
    · exact h3 k
  have start : ∀ {e : Exp} {l : Nat} {t : Ty} {xs : List Var} {m m' : Temps} {s : Stmt} {rest : Option (Stmt × Temps)},
      (match (do if (← e.ty C).like t then (← e.code C).assign l xs else none) with
        | some s => some (s, m)
        | none => rest) = some (s, m') → Dest C t xs m.next →
      (m.next ≤ m'.next ∧ ∀ {env : Env} {σ : Store}, C.Rel env σ →
        Sim P C.ret n (e.run call n env) (Done C t xs m.next σ) s σ) ∨ rest = some (s, m') := by
    intro e l t xs m m' s rest h D
    split at h
    · next s' hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨Nat.le_refl _, direct hs D⟩
    · exact .inr h
  -- How to finish after `atoms`: the parts `zs` go to `xs`.
  have copy : ∀ {l : Nat} {t : Ty} {xs zs : List Var} {m : Nat} {s : Stmt} {v : Val} {env : Env} {σ σ' : Store},
      assigns l xs (zs.map .var) = some s → Dest C t xs m → v.like t = true → reads σ' zs = v.leaves →
      C.Rel env σ' → Keeps C m [] σ σ' → Sim P C.ret n (.ok v env) (Done C t xs m σ) s σ' := by
    intro l t xs zs m s v env σ σ' h D hv hr rel K k
    exact ⟨_, Done.of_setMany D hv rel K (fun _ => rfl), (assigns_run h).1 _ (by rw [evalArgs_vars, hr]) k⟩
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
    cases ho : b.run call n env₁ with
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
    | ret w => rw [ho] at h3; exact h3
    | fault f => rw [ho] at h3; exact h3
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
    | exact copy h2 D (Val.like_like hx hl) (by
        simp only [reads] at v2 ⊢; rw [List.map_take, v2, ← Val.width hx, List.take_left]; rfl) v3 v4
    | exact copy h2 D (Val.like_like hy hl) (by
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
    · exact ⟨σ₂, Done.of_setMany D (Val.like_like h4 hl) v3 v4 h5, h6 k⟩
    · exact h4 k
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
      cases z with
      | true =>
        exact Sim.step (fun k => by simp only [Troth.step, z1]) ((r2 z2).imp fun _ _ _ h => h.before z3 g1)
      | false =>
        exact Sim.step (fun k => by simp only [Troth.step, z1])
          ((r3 z2).imp fun _ _ _ h => h.before z3 (Nat.le_trans g1 g2))
    · intro σ' e he k
      exact .step (by simp only [Troth.step, he]) .refl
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
    have fin : ∀ {v : Val} {env : Env} {σ σ' : Store}, v.like tp = true → C.Rel env σ' → Keeps C m.next [] σ σ' →
        Done C .unit xs m.next σ .unit (p.write env v) (σ'.setMany ys v.leaves) := by
      intro v env σ σ' hv rel K
      refine Done.unit D (Place.slots_write rel hp hv) ?_
      intro y h1 h2 _
      rw [Store.get_setMany_of_not_mem, K y h1 h2 (by simp)]
      intro hy
      have := ((Place.slots_read rel hp).2.2 y hy).2
      simp only [Ctx.limit] at h1
      omega
    split at h
    · next s' hs =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨Nat.le_refl _, ?_⟩
      intro env σ rel k
      rcases direct_run (P := P) (n := n) (call := call) hs rel with ⟨v, h1, h2, h3⟩ | ⟨f, h1, h3⟩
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
      exact ⟨_, fin (Val.like_like v1 hl) v3 v4, (assigns_run h2).1 _ (by rw [evalArgs_vars, v2]) k⟩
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
    obtain ⟨⟨s₁, ys, tb, m₂⟩, h2, I, _, d, _, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := loop_run h1 (ihb l) h2 hm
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
    obtain ⟨⟨s₁, es, ta, m₁⟩, h1, hl, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := operand_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 _ _ k
      exact ⟨Val.like_like v1 hl, .step (by simp only [Troth.step, v2]) .refl⟩
    · intro σ' e _ he k
      exact .step (by simp only [Troth.step, he]) .refl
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
    obtain ⟨p', _, rfl, rfl⟩ := h
    refine ⟨Nat.le_refl _, ?_⟩
    intro env σ rel k
    exact ⟨σ, Done.unit D rel fun _ _ _ _ => rfl, .step rfl .refl⟩
  | call f a iha =>
    intro l t xs m m' s h hm D
    unfold Exp.lower at h
    rcases start h D with h | h
    · exact h
    dsimp only at h
    simp only [bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨fd, hf, ⟨s₁, es, ta, m₁⟩, h1, ⟨hl, hr⟩, rfl, rfl⟩ := h
    obtain ⟨g1, r1⟩ := operand_run (iha l) h1 hm
    refine ⟨g1, ?_⟩
    intro env σ rel
    refine r1 rel ?_ ?_
    · intro v env₁ σ₁ v1 v2 v3 v4 k
      have h2 := calls f fd v hf (Val.like_like v1 hl)
      cases ho : call f v.comps with
      | done w =>
        rw [ho] at h2
        have h3 := Val.like_like h2.1 hr
        exact ⟨_, Done.of_setMany D h3 v3 v4 (fun _ => rfl),
          h2.2 l xs es σ₁ k v2 (by rw [D.length, Val.width h3])⟩
      | fault e => rw [ho] at h2; exact h2 l xs es σ₁ k v2
      | timeout => rw [ho] at h2; exact h2 l xs es σ₁ k v2
    · intro σ' e _ he k
      exact .step (by simp only [Troth.step, he]) .refl

/-! ## Tuples of values -/

theorem comps_tuple : ∀ vs : List Val, (tuple vs).comps = vs
  | [] => rfl
  | v :: vs => by rw [tuple, Val.comps, comps_tuple vs]

theorem tuple_append : ∀ {ts us : List Ty} {v w : Val}, v.like (tupleTy ts) = true → w.like (tupleTy us) = true →
    ∃ u : Val, u.comps = v.comps ++ w.comps ∧ u.like (tupleTy (ts ++ us)) = true ∧ u.leaves = v.leaves ++ w.leaves
  | [], us, v, w, hv, hw => by
    obtain rfl := Val.like_unit hv
    exact ⟨w, rfl, hw, rfl⟩
  | t :: ts, us, v, w, hv, hw => by
    obtain ⟨a, b, rfl, ha, hb⟩ := Val.like_pair hv
    obtain ⟨u, h1, h2, h3⟩ := tuple_append hb hw
    exact ⟨.pair a u, by simp [Val.comps, h1], by simp [Val.like, tupleTy, ha, h2],
      by simp [Val.leaves, h3]⟩

theorem widths_cons (t : Ty) (ts : List Ty) : widths (t :: ts) = t.width + widths ts := by simp [widths]
theorem widths_append (ts us : List Ty) : widths (ts ++ us) = widths ts + widths us := by simp [widths]

theorem flat_length : ∀ ts : List Ty, (ts.flatMap Ty.leaves).length = widths ts
  | [] => rfl
  | t :: ts => by simp only [List.flatMap_cons, List.length_append, Ty.leaves_length, flat_length ts, widths_cons]

theorem tuple_width {ts : List Ty} {v : Val} (h : v.like (tupleTy ts) = true) : v.leaves.length = widths ts := by
  rw [Val.width h]
  clear h
  induction ts with
  | nil => rfl
  | cons t ts ih => rw [tupleTy, Ty.width, ih, widths_cons]

theorem reads_append (σ : Store) (xs ys : List Var) : reads σ (xs ++ ys) = reads σ xs ++ reads σ ys := by
  simp [reads]

/-- The parts of a tuple of variables. -/
theorem reads_pair {σ : Store} {b n k : Nat} {xs ys : List Troth.Val} (h : reads σ (List.range' b (n + k)) = xs ++ ys)
    (hl : xs.length = n) : reads σ (List.range' b n) = xs ∧ reads σ (List.range' (b + n) k) = ys := by
  rw [← List.range'_append_1, reads_append] at h
  exact List.append_inj h (by simp [reads, hl])

theorem tuple_slots {σ : Store} : ∀ {ts : List Ty} {b : Nat} {v : Val}, v.like (tupleTy ts) = true →
    reads σ (List.range' b (widths ts)) = v.leaves → ∀ {x : Nat} {t : Ty}, ts[x]? = some t →
    (Env.get v.comps x).like t = true ∧
      reads σ (List.range' (b + widths (ts.take x)) t.width) = (Env.get v.comps x).leaves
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

theorem ofVars_eval {σ : Store} : ∀ {t : Ty} {b : Nat} {v : Val}, v.like t = true →
    reads σ (List.range' b t.width) = v.leaves → ∀ ρ, (LVal.ofVars b t).eval σ.get ρ = v := by
  intro t
  induction t with
  | unit => intro b v h _ ρ; obtain rfl := Val.like_unit h; rfl
  | int lo hi =>
    intro b v h hr ρ
    obtain ⟨n, rfl⟩ := Val.like_int h
    simp only [reads, Ty.width, List.range'_one, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at hr
    simp [LVal.ofVars, LVal.eval, Term.eval, hr]
  | arr lo hi =>
    intro b v h hr ρ
    obtain ⟨xs, rfl⟩ := Val.like_arr h
    simp only [reads, Ty.width, List.range'_one, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at hr
    simp [LVal.ofVars, LVal.eval, Term.eval, hr, Troth.Val.toArr]
  | pair s t ihs iht =>
    intro b v h hr ρ
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair h
    obtain ⟨h1, h2⟩ := reads_pair hr (Val.width hx)
    simp only [LVal.ofVars, LVal.eval, ihs hx h1, iht hy h2]

theorem valsFrom_eval {σ : Store} : ∀ {ts : List Ty} {b : Nat} {v : Val}, v.like (tupleTy ts) = true →
    reads σ (List.range' b (widths ts)) = v.leaves → ∀ {x : Nat} {w : LVal}, (valsFrom b ts)[x]? = some w →
    ∀ ρ, w.eval σ.get ρ = Env.get v.comps x
  | [], _, _, _, _, _, _, h => by simp [valsFrom] at h
  | s :: ts, b, v, hv, hr, x, w, h => by
    obtain ⟨a, r, rfl, ha, hb⟩ := Val.like_pair hv
    rw [widths_cons] at hr
    obtain ⟨h1, h2⟩ := reads_pair hr (Val.width ha)
    cases x with
    | zero =>
      simp only [valsFrom, List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ofVars_eval ha h1
    | succ x =>
      simp only [valsFrom, List.getElem?_cons_succ] at h
      exact valsFrom_eval hb h2 h

theorem default_leaves : ∀ t : Ty, t.default.leaves = t.leaves.map Troth.Ty.default := by
  intro t
  induction t with
  | pair a b iha ihb => simp only [Ty.default, Val.leaves, Ty.leaves, iha, ihb, List.map_append]
  | _ => rfl

theorem defaults_tuple : ∀ ts : List Ty, (tuple (ts.map Ty.default)).like (tupleTy ts) = true ∧
    (tuple (ts.map Ty.default)).leaves = (ts.flatMap Ty.leaves).map Troth.Ty.default
  | [] => ⟨rfl, rfl⟩
  | t :: ts => by
    obtain ⟨h1, h2⟩ := defaults_tuple ts
    exact ⟨by simp [tuple, tupleTy, Val.like, Ty.default_like, h1],
      by simp only [List.map_cons, tuple, Val.leaves, default_leaves, h2, List.flatMap_cons, List.map_append]⟩

/-! ## Types with ranges -/

theorem valsFit_append : ∀ {vs ws : List Troth.Val} {ts us : List Troth.Ty}, vs.length = ts.length →
    valsFit (vs ++ ws) (ts ++ us) = (valsFit vs ts && valsFit ws us)
  | [], _, [], _, _ => rfl
  | v :: vs, _, t :: ts, _, h => by
    simp only [List.cons_append, valsFit, valsFit_append (vs := vs) (ts := ts) (by simpa using h), Bool.and_assoc]

theorem hasTy_like {v : Val} : ∀ {t : Ty}, v.hasTy t = true → v.like t = true := by
  induction v with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Val.hasTy, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Val.like, iha h.1, ihb h.2, Bool.and_self]
  | _ => intro t h; cases t <;> simp_all [Val.hasTy, Val.like]

theorem hasTy_leaves {v : Val} : ∀ {t : Ty}, v.like t = true → valsFit v.leaves t.leaves = v.hasTy t := by
  induction v with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Val.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Val.leaves, Ty.leaves, Val.hasTy, ← iha h.1, ← ihb h.2]
    exact valsFit_append (by rw [Val.width h.1, Ty.leaves_length])
  | _ => intro t h; cases t <;> simp_all [Val.hasTy, Val.like, Val.leaves, Ty.leaves, valsFit, Troth.Val.hasTy]

theorem argsFit_tuple : ∀ {vs : List Val} {ts : List Ty}, argsFit vs ts = true →
    (tuple vs).like (tupleTy ts) = true ∧ valsFit (tuple vs).leaves (ts.flatMap Ty.leaves) = true
  | [], [], _ => ⟨rfl, rfl⟩
  | v :: vs, t :: ts, h => by
    simp only [argsFit, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := argsFit_tuple h.2
    have h3 := hasTy_like h.1
    refine ⟨by simp [tuple, tupleTy, Val.like, h3, h1], ?_⟩
    rw [tuple, Val.leaves, List.flatMap_cons, valsFit_append (by rw [Val.width h3, Ty.leaves_length]),
      hasTy_leaves h3, h.1, h2]
    rfl
  | [], _ :: _, h | _ :: _, [], h => by simp [argsFit] at h

/-! ## Functions -/

theorem zip_names {xs : List Var} {ts : List Troth.Ty} (h : xs.length = ts.length) :
    names (xs.zip ts) = xs ∧ tys (xs.zip ts) = ts :=
  ⟨List.map_fst_zip (by omega), List.map_snd_zip (by omega)⟩

/-- What `Fn.lower` gives, piece by piece. -/
structure Fn.Lowered (S : Prog) (f : Fn) (g : Troth.Fn) : Prop where
  params : names g.params = List.range' 0 (widths f.params) ∧ tys g.params = f.params.flatMap Ty.leaves
  rets : names g.rets = List.range' (widths f.params) f.ret.width ∧ tys g.rets = f.ret.leaves
  locals : ∃ decls, g.locals = (List.range' (widths f.params + f.ret.width) (widths (f.params ++ f.locals))).zip
    ((f.params ++ f.locals).flatMap Ty.leaves) ++ decls
  req : f.req.form f.scope = some g.req
  ens : f.ens.form { f.scope with result := some (.ofVars (widths f.params) f.ret) } = some g.ens
  dec : f.dec.isSome = g.dec.isSome
  body : ∃ C : Ctx, C.P = S ∧ C.Γ = f.params ++ f.locals ∧ C.base = widths f.params + f.ret.width ∧ C.ret = f.ret ∧
    ∃ copy s es t m m', operand C f.body (f.body.lower C 0) m = some (s, es, t, m') ∧ m.next = C.limit ∧
      t.like f.ret = true ∧
      assigns 0 (List.range' C.base (widths f.params)) ((List.range' 0 (widths f.params)).map .var) = some copy ∧
      g.body = copy.then (s.then (.ret (f.body.label 0) es))

theorem Fn.lower_spec {S : Prog} {f : Fn} {g : Troth.Fn} (h : f.lower S = some g) : f.Lowered S g := by
  simp only [Fn.lower, bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨s, es, t, m⟩, h1, hl, copy, h2, req, h3, ens, h4, dec, h5, rfl⟩ := h
  refine ⟨zip_names (by rw [List.length_range', flat_length]), zip_names (by rw [List.length_range', Ty.leaves_length]), ⟨_, rfl⟩, h3, h4, ?_, ?_⟩
  · cases hd : f.dec with
    | none => simp only [hd, optional, Option.some.injEq] at h5; subst h5; rfl
    | some d =>
      simp only [hd, optional, Option.map_eq_some_iff] at h5
      obtain ⟨_, _, rfl⟩ := h5
      rfl
  · exact ⟨_, rfl, rfl, rfl, rfl, copy, s, es, t, _, m, h1, rfl, hl, h2, rfl⟩

theorem Fn.entry_reads {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P) {v : Val}
    (hv : v.like (tupleTy f.params) = true) :
    reads (g.entry v.leaves) (List.range' 0 (widths f.params)) = v.leaves ∧
    reads (g.entry v.leaves) (List.range' (widths f.params + f.ret.width) (widths (f.params ++ f.locals))) =
      ((f.params ++ f.locals).flatMap Ty.leaves).map Troth.Ty.default := by
  have hp : g.params.map (·.1) = List.range' 0 (widths f.params) := L.params.1
  obtain ⟨decls, hg⟩ := L.locals
  have hw := tuple_width hv
  unfold Troth.Fn.entry
  rw [hp]
  constructor
  · exact reads_setMany (distinct_range' _ _) (by simp [hw])
  · rw [reads_setMany_of_not_mem (by simp only [List.mem_range'_1]; omega)]
    have hz := zip_names (xs := List.range' (widths f.params + f.ret.width) (widths (f.params ++ f.locals)))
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

/-- The body of a function in core does what the body does, up to the return. -/
theorem Fn.lower_run {S : Prog} {P : Troth.Prog} {n : Nat} (calls : CallOk S P (runFn S n) n) {f : Fn} {g : Troth.Fn}
    (L : f.Lowered S g) (ok : g.Ok P) {v : Val} (hv : v.like (tupleTy f.params) = true) (k : Kont) :
    match f.body.run (runFn S n) n (f.entry v.comps) with
    | .ok w _ | .ret w => w.like f.ret = true ∧ Reaches P (.run g.body k (g.entry v.leaves)) (unwind w.leaves k)
    | .fault e => Reaches P (.run g.body k (g.entry v.leaves)) (.fault e)
    | .timeout => Runs P n (.run g.body k (g.entry v.leaves)) := by
  obtain ⟨C, hS, hΓ, hb, hr, copy, s, es, t, m, m', h1, hm, hl, h2, hbody⟩ := L.body
  obtain ⟨e1, e2⟩ := Fn.entry_reads L ok hv
  have hw := tuple_width hv
  subst hS
  -- After the copies, the variables of the body hold the arguments and the defaults.
  have rel : C.Rel (f.entry v.comps) ((g.entry v.leaves).setMany (List.range' C.base (widths f.params)) v.leaves) := by
    obtain ⟨d1, d2⟩ := defaults_tuple f.locals
    obtain ⟨u, u1, u2, u3⟩ := tuple_append hv d1
    rw [comps_tuple] at u1
    have hu : reads ((g.entry v.leaves).setMany (List.range' C.base (widths f.params)) v.leaves)
        (List.range' C.base (widths C.Γ)) = u.leaves := by
      rw [← hb, widths_append, List.flatMap_append, List.map_append] at e2
      have e3 := (reads_pair e2 (by rw [List.length_map, flat_length])).2
      rw [hΓ, widths_append, ← List.range'_append_1, reads_append, u3, d2, ← e3,
        reads_setMany (distinct_range' _ _) (by simp [hw]), reads_setMany_of_not_mem]
      simp only [List.mem_range'_1]
      omega
    have he : f.entry v.comps = u.comps := u1.symm
    refine ⟨by rw [he, tuple_length u2, hΓ], fun x t hx => ?_⟩
    rw [he]
    rw [← hΓ] at u2
    exact tuple_slots u2 hu hx
  have r2 := (operand_run (P := P) (n := n) (Exp.lower_run calls f.body 0) h1 (Nat.le_of_eq hm.symm)).2
    (f := fun w _ => .ret w) (R := fun _ _ _ => False) (u := .ret (f.body.label 0) es) rel
    (fun w env' σ' w1 w2 _ _ k => ⟨by rw [hr]; exact Val.like_like w1 hl, .step (by simp only [Troth.step, w2]) .refl⟩)
    (fun σ' e _ he k => .step (by simp only [Troth.step, he]) .refl)
  have r1 : Sim P C.ret n (.ok .unit (f.entry v.comps))
      (fun _ env σ => env = f.entry v.comps ∧
        σ = (g.entry v.leaves).setMany (List.range' C.base (widths f.params)) v.leaves) copy (g.entry v.leaves) :=
    fun k => ⟨_, ⟨rfl, rfl⟩, (assigns_run h2).1 _ (by rw [evalArgs_vars, e1]) k⟩
  have r := r1.then (f := fun _ env => (f.body.run (runFn C.P n) n env).andThen fun w _ => .ret w)
    (R := fun _ _ _ => False) (t := s.then (.ret (f.body.label 0) es)) (by rintro _ _ _ ⟨rfl, rfl⟩; exact r2) k
  rw [hbody]
  simp only [Out.andThen] at r
  cases ho : f.body.run (runFn C.P n) n (f.entry v.comps) with
  | ok w env => rw [ho] at r; rw [← hr]; exact r
  | ret w => rw [ho] at r; rw [← hr]; exact r
  | fault e => rw [ho] at r; exact r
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

theorem calls_ok {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) : ∀ n, CallOk S P (runFn S n) n
  | 0 => fun _ _ _ _ _ _ _ _ _ _ _ => Runs.zero
  | n + 1 => by
    intro i f v hf hv
    obtain ⟨g, h1, _, L, hg⟩ := Prog.lower_get h ok hf
    have r := Fn.lower_run (calls_ok h ok n) L hg hv
    have hl : v.leaves.length = g.params.length := by
      have := congrArg List.length L.params.1
      simp only [names, List.length_map, List.length_range'] at this
      rw [this, tuple_width hv]
    have enter : ∀ l xs es σ k, evalArgs σ es = .ok v.leaves →
        Troth.step P (.run (.call l xs i es) k σ) = .run g.body (.frame xs σ k) (g.entry v.leaves) := by
      intro l xs es σ k he
      simp only [Troth.step, he, h1, hl, ite_true]
    simp only [runFn, hf]
    cases ho : f.body.run (runFn S n) n (f.entry v.comps) with
    | ok w _ | ret w =>
      rw [ho] at r
      refine ⟨(r .stop).1, fun l xs es σ k he hx => .step (enter l xs es σ k he) ?_⟩
      have := (r (.frame xs σ k)).2
      simpa only [unwind, hx, ite_true] using this
    | fault e => rw [ho] at r; exact fun l xs es σ k he => .step (enter l xs es σ k he) (r _)
    | timeout => rw [ho] at r; exact fun l xs es σ k he => Runs.step (enter l xs es σ k he) (r _)

/-! ## The theorems -/

/-- What `trothck check` decides about a source program. -/
def Prog.check (S : Prog) (cs : List Cert) : Bool :=
  match S.lower with
  | some P => P.check cs
  | none => false

theorem Fn.pre_core {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P)
    {args : List Val} (ha : (tuple args).like (tupleTy f.params) = true) :
    g.req.holds (g.entry (tuple args).leaves) ↔ f.pre args := by
  have he := (Fn.entry_reads L ok ha).1
  have hv : ∀ x w, (valsFrom 0 f.params)[x]? = some w → ∀ ρ, w.eval (g.entry (tuple args).leaves).get ρ = Env.get args x := by
    intro x w hw ρ
    rw [valsFrom_eval ha he hw ρ, comps_tuple]
  exact Spec.form_eval L.req ⟨hv, hv, by simp [Fn.scope], rfl, [], rfl, by simp [Fn.scope]⟩

theorem Fn.post_core {S : Prog} {P : Troth.Prog} {f : Fn} {g : Troth.Fn} (L : f.Lowered S g) (ok : g.Ok P)
    {args : List Val} (ha : (tuple args).like (tupleTy f.params) = true) {w : Val} (hw : w.like f.ret = true) :
    g.post (tuple args).leaves w.leaves ↔ f.post args w := by
  have he := (Fn.entry_reads L ok ha).1
  have hd : ∀ y : Nat, y ∈ List.range' 0 (widths f.params) → y ∉ List.range' (widths f.params) f.ret.width := by
    simp only [List.mem_range'_1]; omega
  have hv : ∀ x u, (valsFrom 0 f.params)[x]? = some u → ∀ ρ,
      u.eval ((g.entry (tuple args).leaves).setMany (names g.rets) w.leaves).get ρ = Env.get args x := by
    intro x u hu ρ
    rw [L.rets.1, valsFrom_eval ha (by rw [reads_setMany_of_not_mem hd, he]) hu ρ, comps_tuple]
  refine Spec.form_eval L.ens ⟨hv, hv, ?_, rfl, [], rfl, by simp [Fn.scope]⟩
  intro u hu ρ
  simp only [Option.some.injEq] at hu
  subst hu
  rw [L.rets.1]
  exact ofVars_eval hw (reads_setMany (distinct_range' _ _) (by simp [Val.width hw])) ρ

/-- **The lowering keeps every outcome**, also of programs that nobody has verified. A run that is still going when
the fuel is used up is also still going in core, after at least as many steps. -/
theorem source_run {S : Prog} {P : Troth.Prog} (h : S.lower = some P) (ok : P.ok = true) {i : Nat} {f : Fn}
    (hf : S[i]? = some f) {args : List Val} (ha : argsFit args f.params = true) (n : Nat) :
    ∃ g, P[i]? = some g ∧
      match runFn S (n + 1) i args with
      | .done v => ∃ m, runN P m (g.start (tuple args).leaves) = .done v.leaves
      | .fault e => ∃ m, runN P m (g.start (tuple args).leaves) = .fault e
      | .timeout => ∃ m s k σ, n ≤ m ∧ runN P m (g.start (tuple args).leaves) = .run s k σ := by
  obtain ⟨g, hg, _, L, hok⟩ := Prog.lower_get h ok hf
  refine ⟨g, hg, ?_⟩
  have r := Fn.lower_run (calls_ok h ok n) L hok (argsFit_tuple ha).1 .stop
  rw [comps_tuple] at r
  simp only [runFn, hf]
  cases ho : f.body.run (runFn S n) n (f.entry args) <;> rw [ho] at r
  · exact r.2
  · exact r.2
  · exact r
  · exact r

/-- **Soundness for source programs** (partial correctness). If the checker accepts the certificates for `S`, then no
call of a function with arguments of the right types that satisfy `requires` faults, whatever the fuel, and if it
returns, the result has the right type and satisfies `ensures`. -/
theorem source_sound {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) (n : Nat) :
    match runFn S n i args with
    | .done v => v.hasTy f.ret = true ∧ f.post args v
    | .fault _ => False
    | .timeout => True := by
  simp only [Prog.check] at h
  split at h <;> try simp only [Bool.false_eq_true] at h
  next P hP =>
  have ok := (Troth.Prog.check_sound h).1
  obtain ⟨g, _, hg, L, hok⟩ := Prog.lower_get hP ok hf
  obtain ⟨a1, a2⟩ := argsFit_tuple ha
  have core := verified_sound h hg (vs := (tuple args).leaves) (by rw [L.params.2]; exact a2)
    ((Fn.pre_core L hok a1).mpr hreq)
  cases n with
  | zero => trivial
  | succ n =>
    have r := Fn.lower_run (calls_ok hP ok n) L hok a1 .stop
    rw [comps_tuple] at r
    have fin : ∀ {w : Val}, w.like f.ret = true →
        Reaches P (.run g.body .stop (g.entry (tuple args).leaves)) (unwind w.leaves .stop) →
        w.hasTy f.ret = true ∧ f.post args w := by
      rintro w hw ⟨m, hm⟩
      have := core m
      rw [Troth.Fn.start, hm] at this
      simp only [unwind] at this
      rw [L.rets.2, hasTy_leaves hw] at this
      exact ⟨this.1, (Fn.post_core L hok a1 hw).mp this.2⟩
    simp only [runFn, hf]
    cases ho : f.body.run (runFn S n) n (f.entry args) with
    | ok w _ | ret w => rw [ho] at r; exact fin r.1 r.2
    | fault e =>
      rw [ho] at r
      obtain ⟨m, hm⟩ := r
      have := core m
      rw [Troth.Fn.start, hm] at this
      exact this
    | timeout => trivial

/-- **Total correctness for source programs.** If the checker accepts and `f` has a measure, then every such call
returns, given enough fuel, with a result that satisfies `ensures`. -/
theorem source_total {S : Prog} {cs : List Cert} (h : S.check cs = true) {i : Nat} {f : Fn} (hf : S[i]? = some f)
    (hd : f.dec.isSome = true) {args : List Val} (ha : argsFit args f.params = true) (hreq : f.pre args) :
    ∃ n v, runFn S n i args = .done v ∧ v.hasTy f.ret = true ∧ f.post args v := by
  have part := source_sound h hf ha hreq
  simp only [Prog.check] at h
  split at h <;> try simp only [Bool.false_eq_true] at h
  next P hP =>
  have ok := (Troth.Prog.check_sound h).1
  obtain ⟨g, _, hg, L, hok⟩ := Prog.lower_get hP ok hf
  obtain ⟨a1, a2⟩ := argsFit_tuple ha
  obtain ⟨n, rs, hn, _, _⟩ := verified_total h hg (by rw [← L.dec]; exact hd) (vs := (tuple args).leaves)
    (by rw [L.params.2]; exact a2) ((Fn.pre_core L hok a1).mpr hreq)
  have part := part (n + 1)
  refine ⟨n + 1, ?_⟩
  cases ho : runFn S (n + 1) i args with
  | done v => rw [ho] at part; exact ⟨v, rfl, part⟩
  | fault e => rw [ho] at part; exact part.elim
  | timeout =>
    have r := Fn.lower_run (calls_ok hP ok n) L hok a1 .stop
    rw [comps_tuple] at r
    simp only [runFn, hf] at ho
    cases hb : f.body.run (runFn S n) n (f.entry args) <;> rw [hb] at ho r <;> simp only [reduceCtorEq] at ho
    exact absurd r (Runs.done hn)

end Troth.Src
