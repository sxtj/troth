import Troth.LowerRun

/-!
# Elements of arrays in calls

A call can change elements of arrays, as in `f(&mut a[i])`. The lowered code copies them to new variables, checks what
`Place.check` checks, calls, and copies them back. Here is what each of these steps does.
-/

namespace Troth.Src

variable {E : Store} {C : Ctx} {P : Troth.Prog} {T : Val → Env → List Troth.Val → Prop} {n : Nat} {audit : Bool}

/-- The element in the store. -/
def Lent.value (u : Lent) (σ : Store) : Troth.Val := .int (getI (σ.get u.arr).toArr (σ.get u.idx).toInt)

def Lent.inside (u : Lent) (σ : Store) : Bool := inBounds (σ.get u.arr).toArr (σ.get u.idx).toInt

/-- What `Place.lend` gives, if the source variables are in the store `σ`. -/
structure Lends (C : Ctx) (p : Place) (m m' : Nat) (ys : List Var) (t : Ty) (us : List Lent) (env : Env) (σ : Store) :
    Prop where
  like : (p.read env).like t = true
  length : ys.length = t.width
  vars : ∀ y : Nat, y ∈ ys → y < C.limit ∨ m ≤ y ∧ y < m'
  lent : ∀ u ∈ us, (u.arr < C.limit ∧ u.idx < C.limit ∧ m ≤ u.tmp ∧ u.tmp < m') ∧
    ∃ ns i, σ.get u.arr = .arr ns ∧ σ.get u.idx = .int i
  new : distinct (us.map Lent.tmp) = true
  inside : p.parts.all (·.inside env) = us.all (·.inside σ)
  /-- After the elements were copied. -/
  reads : ∀ σ' : Store, (∀ y : Nat, y < C.limit → σ'.get y = σ.get y) → (∀ u ∈ us, σ'.get u.tmp = u.value σ) →
    reads σ' ys = (p.read env).leaves t

theorem Place.lend_slots {p : Place} {m m' : Temps} {ys : List Var} {t : Ty} {us : List Lent}
    (h : (do let (xs, t) ← p.slots C; some (xs, t, ([] : List Lent), m)) = some (ys, t, us, m')) :
    p.slots C = some (ys, t) ∧ us = [] ∧ m' = m := by
  simp only [bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨xs, u⟩, h, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨h, rfl, rfl⟩

theorem Place.lend_elem {p : Place} {i : Nat} {m m' : Temps} {ys : List Var} {t : Ty} {us : List Lent}
    (h : (Place.elem p i).lend C m = some (ys, t, us, m')) : ∃ a x lo hi lo' hi', p.slots C = some ([a], .arr lo hi) ∧
      (Place.var i).slots C = some ([x], .int lo' hi') ∧ ys = [m.next] ∧ t = .int lo hi ∧ us = [⟨a, x, m.next⟩] ∧
      m'.next = m.next + 1 := by
  simp only [Place.lend] at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  next a lo hi x lo' hi' h1 h2 =>
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨a, x, lo, hi, lo', hi', h1, h2, rfl, rfl, rfl, rfl⟩

theorem Place.lend_pair {p q : Place} {m m' : Temps} {ys : List Var} {t : Ty} {us : List Lent}
    (h : (Place.pair p q).lend C m = some (ys, t, us, m')) : ∃ xs a us₁ m₁ zs b us₂, p.lend C m = some (xs, a, us₁, m₁) ∧
      q.lend C m₁ = some (zs, b, us₂, m') ∧ ys = xs ++ zs ∧ t = .pair a b ∧ us = us₁ ++ us₂ := by
  simp only [Place.lend, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨xs, a, us₁, m₁⟩, h1, ⟨zs, b, us₂, m₂⟩, h2, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨xs, a, us₁, m₁, zs, b, us₂, h1, h2, rfl, rfl, rfl⟩

theorem Place.lend_next : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty} {us : List Lent},
    p.lend C m = some (ys, t, us, m') → m.next ≤ m'.next := by
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t us h
    obtain ⟨_, _, _, _, _, _, _, h1, h2, _⟩ := Place.lend_pair h
    exact Nat.le_trans (ihp h1) (ihq h2)
  | elem p i =>
    intro m m' ys t us h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := Place.lend_elem h
    omega
  | _ =>
    intro m m' ys t us h
    obtain ⟨_, _, rfl⟩ := Place.lend_slots h
    exact Nat.le_refl _

theorem distinct_append_of {xs ys : List Var} (hx : distinct xs = true) (hy : distinct ys = true)
    (h : ∀ x ∈ xs, x ∉ ys) : distinct (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hx
    simp only [List.cons_append, distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.mem_append, not_or]
    exact ⟨⟨hx.1, h x (.head _)⟩, ih hx.2 fun y hy => h y (.tail _ hy)⟩

/-- The array and the index of an element, in the variables and in the store. -/
theorem elem_read {env : Env} {σ : Store} (R : C.Rel E env σ) {p : Place} {i : Nat} {a x : Var} {lo hi lo' hi' : Int}
    (ha : p.slots C = some ([a], .arr lo hi)) (hx : (Place.var i).slots C = some ([x], .int lo' hi')) :
    ∃ ns k, p.read env = .arr ns ∧ σ.get a = .arr ns ∧ env.get i = .int k ∧ σ.get x = .int k ∧ a < C.limit ∧
      x < C.limit := by
  obtain ⟨h1, h2, h3⟩ := Place.slots_read R ha
  obtain ⟨h4, h5, h6⟩ := Place.slots_read R hx
  obtain ⟨ns, h1⟩ := Val.like_arr h1
  obtain ⟨k, h4⟩ := Val.like_int h4
  simp only [h1, Src.reads, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at h2
  simp only [Place.read] at h4 h5
  simp only [h4, Src.reads, List.map_cons, List.map_nil, Val.leaves, List.cons.injEq, and_true] at h5
  exact ⟨ns, k, h1, h2, h4, h5, (h3 a (.head _)).2, (h6 x (.head _)).2⟩

theorem Place.lend_spec {env : Env} {σ : Store} (R : C.Rel E env σ) : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty}
    {us : List Lent}, p.lend C m = some (ys, t, us, m') → C.limit ≤ m.next →
      Lends C p m.next m'.next ys t us env σ := by
  have plain : ∀ {p : Place} {m : Nat} {ys : List Var} {t : Ty}, p.parts.all (·.inside env) = true →
      p.slots C = some (ys, t) → C.limit ≤ m → Lends C p m m ys t [] env σ := by
    intro p m ys t hp h hm
    obtain ⟨h1, h2, h3⟩ := Place.slots_read R h
    refine ⟨h1, ?_, fun y hy => .inl (h3 y hy).2, by simp, rfl, hp, fun σ' h4 _ => ?_⟩
    · have := congrArg List.length h2
      rwa [Src.reads, List.length_map, Val.width h1] at this
    · rw [← h2]
      exact List.map_congr_left fun y hy => h4 y (h3 y hy).2
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t us h hm
    obtain ⟨xs, a, us₁, m₁, zs, b, us₂, h1, h2, rfl, rfl, rfl⟩ := Place.lend_pair h
    have g1 := Place.lend_next h1
    have g2 := Place.lend_next h2
    have L := ihp h1 hm
    have M := ihq h2 (Nat.le_trans hm g1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Place.read, Val.like, L.like, M.like, Bool.and_self]
    · rw [List.length_append, L.length, M.length, Ty.width]
    · intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact (L.vars y hy).imp id fun h => ⟨h.1, by omega⟩
      · exact (M.vars y hy).imp id fun h => ⟨by omega, h.2⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := L.lent u hu
        exact ⟨⟨h1, h2, h3, Nat.lt_of_lt_of_le h4 g2⟩, h5⟩
      · obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := M.lent u hu
        exact ⟨⟨h1, h2, Nat.le_trans g1 h3, h4⟩, h5⟩
    · rw [List.map_append]
      refine distinct_append_of L.new M.new fun x hx hx' => ?_
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hx'
      have h1 := (L.lent u hu).1.2.2.2
      have h2 := (M.lent w hw).1.2.2.1
      rw [he] at h2
      exact absurd h1 (Nat.not_lt_of_le h2)
    · rw [Place.parts, List.all_append, L.inside, M.inside, List.all_append]
    · intro σ' h3 h4
      rw [reads_append, L.reads σ' h3 fun u hu => h4 u (List.mem_append_left _ hu),
        M.reads σ' h3 fun u hu => h4 u (List.mem_append_right _ hu)]
      rfl
  | elem p i =>
    intro m m' ys t us h hm
    obtain ⟨a, x, lo, hi, lo', hi', h1, h2, rfl, rfl, rfl, h3⟩ := Place.lend_elem h
    obtain ⟨ns, k, e1, e2, e3, e4, e5, e6⟩ := elem_read R h1 h2
    refine ⟨rfl, rfl, ?_, ?_, rfl, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_singleton] at hy
      exact .inr ⟨Nat.le_of_eq hy.symm, by rw [hy, h3]; exact Nat.lt_succ_self _⟩
    · intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      exact ⟨⟨e5, e6, Nat.le_refl _, by rw [h3]; exact Nat.lt_succ_self _⟩, ns, k, e2, e4⟩
    · simp [Place.parts, Place.inside, Lent.inside, e1, e2, e3, e4, Val.toArr, Val.toInt, Troth.Val.toArr, Troth.Val.toInt]
    · intro σ' _ h4
      simp [Src.reads, h4 _ (.head _), Lent.value, Place.read, Val.leaves, e1, e2, e3, e4, Val.toArr, Val.toInt,
        Troth.Val.toArr, Troth.Val.toInt]
  | _ =>
    intro m m' ys t us h hm
    obtain ⟨h1, rfl, rfl⟩ := Place.lend_slots h
    exact plain rfl h1 hm

/-! ## Copying the elements out -/

/-- Values that change only from `C.limit` on don't matter for the source variables. -/
theorem Rel.agree {env : Env} {σ σ' : Store} (h : ∀ y : Nat, y < C.limit → σ'.get y = σ.get y) (R : C.Rel E env σ) :
    C.Rel E env σ' := by
  refine ⟨R.len, fun x t hx => ⟨(R.var x t hx).1, ?_⟩, fun y hy => ?_⟩
  · rw [← (R.var x t hx).2]
    exact List.map_congr_left fun y hy => h y (slots_lt hx y hy).2
  · rw [h y (by simp only [Ctx.limit]; omega), R.entry y hy]

/-- Something that isn't a fault says that the condition is true. -/
theorem Sim.when {b : Bool} {v : Val} {env : Env} {f : Fault} {Q : Val → Env → Store → Prop} {s : Stmt} {σ : Store}
    (h : Sim audit P T n (if b then .ok v env else .fault f) Q s σ) :
    Sim audit P T n (if b then .ok v env else .fault f) (fun v env σ' => b = true ∧ Q v env σ') s σ := by
  cases b
  · exact h
  · exact h.imp fun _ _ _ h => ⟨rfl, h⟩

theorem takeOut_run {l : Nat} {env : Env} : ∀ {us : List Lent} {σ : Store}, distinct (us.map Lent.tmp) = true →
    (∀ u ∈ us, (u.arr < C.limit ∧ u.idx < C.limit ∧ C.limit ≤ u.tmp) ∧ ∃ ns i, σ.get u.arr = .arr ns ∧ σ.get u.idx = .int i) →
    Sim audit P T n (if us.all (·.inside σ) then .ok .unit env else .fault .bounds)
      (fun _ env' σ' => env' = env ∧ (us = [] → σ' = σ) ∧ (∀ y : Nat, y ∉ us.map Lent.tmp → σ'.get y = σ.get y) ∧
        ∀ u ∈ us, σ'.get u.tmp = u.value σ) (takeOut l us) σ
  | [], σ, _, _ => fun k => ⟨σ, ⟨rfl, fun _ => rfl, fun _ _ => rfl, by simp⟩, .refl⟩
  | u :: us, σ, hd, h => by
    simp only [List.map_cons, distinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at hd
    obtain ⟨⟨h1, h2, h3⟩, ns, i, h4, h5⟩ := h u (.head _)
    have he : AExp.eval σ (.idx (.var u.arr) (.var u.idx)) = if inBounds ns i then .ok (.int (getI ns i)) else .error .bounds := by
      simp only [AExp.eval, h4, h5, Res.arr, Res.int, bind, Except.bind]
    have hi : u.inside σ = inBounds ns i := by simp only [Lent.inside, h4, h5, Troth.Val.toArr, Troth.Val.toInt]
    have step : Sim audit P T n (if u.inside σ then .ok .unit env else .fault .bounds)
        (fun _ env' σ' => env' = env ∧ σ' = σ.set u.tmp (u.value σ)) (.assign l u.tmp (.idx (.var u.arr) (.var u.idx))) σ := by
      intro k
      cases hb : inBounds ns i <;> rw [hi, hb]
      · exact .step (by simp only [Troth.step, he, hb]; rfl) .refl
      · refine ⟨_, ⟨rfl, rfl⟩, .step ?_ .refl⟩
        simp only [Troth.step, he, hb, ite_true, Lent.value, h4, h5, Troth.Val.toArr, Troth.Val.toInt]
    -- The other elements are where they were.
    have same : ∀ w ∈ us, (σ.set u.tmp (u.value σ)).get w.arr = σ.get w.arr ∧ (σ.set u.tmp (u.value σ)).get w.idx = σ.get w.idx := by
      intro w hw
      obtain ⟨⟨w1, w2, _⟩, _⟩ := h w (.tail _ hw)
      rw [Store.get_set, Store.get_set, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le w1 h3)),
        ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le w2 h3))]
      exact ⟨rfl, rfl⟩
    have rest := takeOut_run (l := l) (env := env) (us := us)
      (σ := σ.set u.tmp (u.value σ)) hd.2 fun w hw => by
        rw [(same w hw).1, (same w hw).2]
        exact h w (.tail _ hw)
    have ha : us.all (·.inside (σ.set u.tmp (u.value σ))) = us.all (·.inside σ) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      exact forall_congr' fun w => forall_congr' fun hw => by
        rw [Lent.inside, Lent.inside, (same w hw).1, (same w hw).2]
    have := step.then (f := fun _ _ => if us.all (·.inside σ) then .ok .unit env else .fault .bounds) (t := takeOut l us)
      (R := fun _ env' σ' => env' = env ∧ (u :: us = [] → σ' = σ) ∧ (∀ y : Nat, y ∉ (u :: us).map Lent.tmp → σ'.get y = σ.get y) ∧
        ∀ w ∈ u :: us, σ'.get w.tmp = w.value σ) (by
      rintro _ _ _ ⟨rfl, rfl⟩
      rw [ha] at rest
      refine rest.imp ?_
      rintro _ _ σ' ⟨r1, _, r2, r3⟩
      refine ⟨r1, by simp, fun y hy => ?_, fun w hw => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or] at hy
        rw [r2 y hy.2, Store.get_set, ite_eq_right hy.1]
      · rcases List.mem_cons.mp hw with rfl | hw
        · rw [r2 _ hd.1, Store.get_set, ite_eq_left rfl]
        · rw [r3 w hw]
          show Troth.Val.int (getI ((σ.set u.tmp (u.value σ)).get w.arr).toArr ((σ.set u.tmp (u.value σ)).get w.idx).toInt) = _
          rw [(same w hw).1, (same w hw).2]
          rfl)
    have ho : (if (u :: us).all (·.inside σ) then .ok .unit env else .fault .bounds : Out) =
        (if u.inside σ then .ok .unit env else .fault .bounds : Out).andThen fun _ _ =>
          if us.all (·.inside σ) then .ok .unit env else .fault .bounds := by
      rw [List.all_cons]
      cases u.inside σ <;> rfl
    rw [ho]
    exact this

/-! ## Comparing indices -/

theorem differ_run {l : Nat} {env : Env} {σ : Store} : ∀ {ps : List (Nat × Nat)},
    (∀ i j, (i, j) ∈ ps → (∃ k, env.get i = .int k ∧ σ.get (C.base + widths (C.Γ.take i)) = .int k) ∧
      ∃ k, env.get j = .int k ∧ σ.get (C.base + widths (C.Γ.take j)) = .int k) →
    Sim audit P T n (if ps.any fun (i, j) => (env.get i).toInt == (env.get j).toInt then .fault .assert else .ok .unit env)
      (fun _ env' σ' => env' = env ∧ σ' = σ) (differ C l ps) σ
  | [], _ => fun k => ⟨σ, ⟨rfl, rfl⟩, .refl⟩
  | (i, j) :: ps, h => by
    obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := h i j (.head _)
    have step : Sim audit P T n (if a == b then .fault .assert else .ok .unit env) (fun _ env' σ' => env' = env ∧ σ' = σ)
        (.assert l (.not (.cmp .eq (.var (C.base + widths (C.Γ.take i))) (.var (C.base + widths (C.Γ.take j)))))) σ := by
      intro k
      by_cases hab : a = b
      · rw [ite_eq_left (beq_iff_eq.mpr hab)]
        exact .step (by simp [Troth.step, BExp.eval, AExp.eval, a2, b2, Res.int, bind, Except.bind, Cmp.eval, hab]) .refl
      · rw [ite_eq_right fun h => hab (beq_iff_eq.mp h)]
        exact ⟨σ, ⟨rfl, rfl⟩, .step (by simp [Troth.step, BExp.eval, AExp.eval, a2, b2, Res.int, bind, Except.bind, Cmp.eval, hab]) .refl⟩
    have rest := differ_run (l := l) (ps := ps) fun i j hij => h i j (.tail _ hij)
    have := step.then (f := fun _ _ => if ps.any fun (i, j) => (env.get i).toInt == (env.get j).toInt then .fault .assert else .ok .unit env)
      (t := differ C l ps) (R := fun _ env' σ' => env' = env ∧ σ' = σ) (by rintro _ _ _ ⟨rfl, rfl⟩; exact rest)
    have ho : (if ((i, j) :: ps).any fun (i, j) => (env.get i).toInt == (env.get j).toInt then .fault .assert else .ok .unit env : Out) =
        (if a == b then .fault .assert else .ok .unit env : Out).andThen fun _ _ =>
          if ps.any fun (i, j) => (env.get i).toInt == (env.get j).toInt then .fault .assert else .ok .unit env := by
      simp only [List.any_cons, a1, b1, Val.toInt]
      cases a == b <;> rfl
    rw [ho]
    exact this

/-! ## Copying them back -/

/-- The store after `putBack`. -/
def back (σ : Store) (us : List Lent) : Store :=
  us.foldl (fun σ u => σ.set u.arr (.arr (setI (σ.get u.arr).toArr (σ.get u.idx).toInt (σ.get u.tmp).toInt))) σ

theorem putBack_run {l : Nat} : ∀ {us : List Lent} {σ : Store},
    (∀ u ∈ us, ∃ ns i e, σ.get u.arr = .arr ns ∧ σ.get u.idx = .int i ∧ σ.get u.tmp = .int e ∧ inBounds ns i = true) →
    ∀ k, Reaches P (.run (putBack l us) k σ) (.run .skip k (back σ us))
  | [], _, _, _ => .refl
  | u :: us, σ, h, k => by
    obtain ⟨ns, i, e, h1, h2, h3, h4⟩ := h u (.head _)
    have step : ∀ k, Reaches P (.run (.store l u.arr (.var u.idx) (.var u.tmp)) k σ) (.run .skip k (σ.set u.arr (.arr (setI ns i e)))) :=
      fun k => .step (by simp only [Troth.step, AExp.eval, h1, h2, h3, Res.int, h4, ite_true]) .refl
    refine then_reaches (c := fun k => .run .skip k (back σ (u :: us))) (by simp) step (fun k => ?_) k
    have := putBack_run (l := l) (us := us) (σ := σ.set u.arr (.arr (setI ns i e))) (fun w hw => ?_) k
    · simpa only [back, List.foldl_cons, h1, h2, h3, Troth.Val.toArr, Troth.Val.toInt] using this
    · obtain ⟨ms, j, f, w1, w2, w3, w4⟩ := h w (.tail _ hw)
      -- An integer isn't in the variable of an array.
      have ne : ∀ {x : Var} {z : Int}, σ.get x = .int z → x ≠ u.arr := by
        intro x z hx he
        rw [he, h1] at hx
        simp at hx
      rw [Store.get_set, Store.get_set, Store.get_set, ite_eq_right (ne w2), ite_eq_right (ne w3)]
      by_cases ha : w.arr = u.arr
      · rw [ha, h1] at w1
        simp only [Troth.Val.arr.injEq] at w1
        subst w1
        exact ⟨setI ns i e, j, f, by rw [ite_eq_left ha], w2, w3, by
          simpa only [inBounds, setI_length] using w4⟩
      · exact ⟨ms, j, f, by rw [ite_eq_right ha, w1], w2, w3, w4⟩

theorem back_get : ∀ {us : List Lent} {σ : Store} {y : Var}, (∀ u ∈ us, y ≠ u.arr) → (back σ us).get y = σ.get y
  | [], _, _, _ => rfl
  | u :: us, σ, y, h => by
    rw [back, List.foldl_cons]
    refine (back_get (us := us) fun w hw => h w (.tail _ hw)).trans ?_
    rw [Store.get_set, ite_eq_right (h u (.head _))]

theorem Same.back : ∀ {us : List Lent} {σ σ' : Store}, Same σ σ' → Same (back σ us) (back σ' us)
  | [], _, _, h => h
  | u :: us, σ, σ', h => by
    simp only [Src.back, List.foldl_cons, h u.arr, h u.idx, h u.tmp]
    exact Same.back (h.set _ _)

theorem Same.trans {σ₁ σ₂ σ₃ : Store} (h : Same σ₁ σ₂) (h' : Same σ₂ σ₃) : Same σ₁ σ₃ := fun y => (h y).trans (h' y)

theorem setMany_set : ∀ {ys : List Var} {vs : List Troth.Val} {σ : Store} {x : Var} {v : Troth.Val}, x ∉ ys →
    Same ((σ.setMany ys vs).set x v) ((σ.set x v).setMany ys vs)
  | [], _, _, _, _, _ => fun _ => rfl
  | _ :: _, [], _, _, _, _ => fun _ => rfl
  | y :: ys, w :: vs, σ, x, v, h => by
    simp only [List.mem_cons, not_or] at h
    refine (setMany_set (ys := ys) (vs := vs) (σ := σ.set y w) h.2).trans (Same.setMany fun z => ?_)
    simp only [Store.get_set]
    split <;> split <;> simp_all

/-- Copying back doesn't care when other variables are written. -/
theorem back_setMany : ∀ {us : List Lent} {ys : List Var} {vs : List Troth.Val} {σ : Store},
    (∀ u ∈ us, u.arr ∉ ys ∧ u.idx ∉ ys ∧ u.tmp ∉ ys) → Same (back (σ.setMany ys vs) us) ((back σ us).setMany ys vs)
  | [], _, _, _, _ => fun _ => rfl
  | u :: us, ys, vs, σ, h => by
    obtain ⟨h1, h2, h3⟩ := h u (.head _)
    simp only [back, List.foldl_cons, Store.get_setMany_of_not_mem h1, Store.get_setMany_of_not_mem h2,
      Store.get_setMany_of_not_mem h3]
    exact (Same.back (setMany_set h1)).trans (back_setMany fun w hw => h w (.tail _ hw))

/-- Writing to the places of a call is writing to its variables and copying the elements back. -/
theorem Place.lend_write : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty} {us : List Lent} {env : Env} {σ : Store}
    {v : Val}, C.Rel E env σ → p.lend C m = some (ys, t, us, m') → C.limit ≤ m.next → v.like t = true →
    (∀ u ∈ us, u.arr ∉ ys ∧ u.idx ∉ ys) → C.Rel E (p.write env v) (back (σ.setMany ys (v.leaves t)) us) := by
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t us env σ v R h hm hv ha
    obtain ⟨xs, a, us₁, m₁, zs, b, us₂, h1, h2, rfl, rfl, rfl⟩ := Place.lend_pair h
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    have L := Place.lend_spec R h1 hm
    have g1 := Place.lend_next h1
    have hl : xs.length = (x.leaves a).length := by rw [L.length, Val.width hx]
    have R₁ := ihp R h1 hm hx fun u hu =>
      (ha u (List.mem_append_left _ hu)).imp (fun h h' => h (List.mem_append_left _ h')) fun h h' => h (List.mem_append_left _ h')
    have R₂ := ihq R₁ h2 (Nat.le_trans hm g1) hy fun u hu =>
      (ha u (List.mem_append_right _ hu)).imp (fun h h' => h (List.mem_append_right _ h')) fun h h' => h (List.mem_append_right _ h')
    have M := Place.lend_spec R₁ h2 (Nat.le_trans hm g1)
    simp only [Place.write, Val.fst, Val.snd, Val.leaves, setMany_append hl]
    rw [back, List.foldl_append]
    refine R₂.same (Same.back ?_)
    intro w
    refine (back_setMany (fun u hu => ?_) w).symm
    refine ⟨fun h' => (ha u (List.mem_append_left _ hu)).1 (List.mem_append_right _ h'),
      fun h' => (ha u (List.mem_append_left _ hu)).2 (List.mem_append_right _ h'), fun h' => ?_⟩
    obtain ⟨_, _, h3, h4⟩ := (L.lent u hu).1
    rcases M.vars u.tmp h' with h5 | h5
    · exact absurd (Nat.lt_of_lt_of_le h5 (Nat.le_trans hm h3)) (Nat.lt_irrefl _)
    · exact absurd h4 (Nat.not_lt_of_le h5.1)
  | elem p i =>
    intro m m' ys t us env σ v R h hm hv _
    obtain ⟨a, x, lo, hi, lo', hi', h1, h2, rfl, rfl, rfl, _⟩ := Place.lend_elem h
    obtain ⟨ns, k, e1, e2, e3, e4, e5, e6⟩ := elem_read R h1 h2
    obtain ⟨e, rfl⟩ := Val.like_int hv
    have R₁ : C.Rel E env (σ.set m.next (.int e)) :=
      Rel.setMany (xs := [m.next]) (vs := [.int e]) (fun y hy => by simp only [List.mem_singleton] at hy; omega) R
    have := Place.slots_write (v := .arr (setI ns k e)) R₁ h1 rfl
    have na : a ≠ m.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le e5 hm)
    have nx : x ≠ m.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le e6 hm)
    simp only [Place.write, e1, e3, Val.toArr, Val.toInt]
    simpa only [Val.leaves, Store.setMany, back, List.foldl_cons, List.foldl_nil, Store.get_set, ite_eq_right na,
      ite_eq_right nx, ite_true, e2, e4, Troth.Val.toArr, Troth.Val.toInt] using this
  | _ =>
    intro m m' ys t us env σ v R h hm hv _
    obtain ⟨h1, rfl, rfl⟩ := Place.lend_slots h
    exact Place.slots_write R h1 hv

/-- After the call, the new variables hold integers. -/
theorem Place.lend_tmp {env : Env} {σ : Store} (R : C.Rel E env σ) : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty}
    {us : List Lent}, p.lend C m = some (ys, t, us, m') → C.limit ≤ m.next → ∀ {v : Val} {σ' : Store}, v.like t = true →
      ∀ u ∈ us, ∃ e, (σ'.setMany ys (v.leaves t)).get u.tmp = .int e := by
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t us h hm v σ' hv u hu
    obtain ⟨xs, a, us₁, m₁, zs, b, us₂, h1, h2, rfl, rfl, rfl⟩ := Place.lend_pair h
    obtain ⟨x, y, rfl, hx, hy⟩ := Val.like_pair hv
    have L := Place.lend_spec R h1 hm
    have hm₁ := Nat.le_trans hm (Place.lend_next h1)
    have M := Place.lend_spec R h2 hm₁
    rw [Val.leaves, setMany_append (by rw [L.length, Val.width hx])]
    rcases List.mem_append.mp hu with hu | hu
    · rw [Store.get_setMany_of_not_mem fun h' => ?_]
      · exact ihp h1 hm hx u hu
      · obtain ⟨_, _, h3, h4⟩ := (L.lent u hu).1
        rcases M.vars u.tmp h' with h5 | h5
        · exact absurd (Nat.lt_of_lt_of_le h5 (Nat.le_trans hm h3)) (Nat.lt_irrefl _)
        · exact absurd h4 (Nat.not_lt_of_le h5.1)
    · exact ihq h2 hm₁ hy u hu
  | elem p i =>
    intro m m' ys t us h hm v σ' hv u hu
    obtain ⟨a, x, lo, hi, lo', hi', _, _, rfl, rfl, rfl, _⟩ := Place.lend_elem h
    obtain ⟨e, rfl⟩ := Val.like_int hv
    simp only [List.mem_singleton] at hu
    subst hu
    exact ⟨e, by simp only [Val.leaves, Store.setMany, Store.get_set, ite_true]⟩
  | _ =>
    intro m m' ys t us h _ v σ' _ u hu
    obtain ⟨_, rfl, _⟩ := Place.lend_slots h
    simp at hu

theorem Place.lend_none : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty}, p.lend C m = some (ys, t, [], m') →
    ∀ q i, Place.elem q i ∉ p.parts := by
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t h r i hi
    obtain ⟨_, _, _, _, _, _, _, h1, h2, _, _, h3⟩ := Place.lend_pair h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h3.symm
    exact (List.mem_append.mp hi).elim (ihp h1 r i) (ihq h2 r i)
  | elem p i =>
    intro m m' ys t h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ := Place.lend_elem h
    simp at h
  | _ => intro m m' ys t _ r i hi; simp [Place.parts] at hi

/-- The indices that `clashes` compares are integers. -/
theorem Place.lend_idx {env : Env} {σ : Store} (R : C.Rel E env σ) : ∀ {p : Place} {m m' : Temps} {ys : List Var} {t : Ty}
    {us : List Lent}, p.lend C m = some (ys, t, us, m') → ∀ q i, Place.elem q i ∈ p.parts →
      ∃ k, env.get i = .int k ∧ σ.get (C.base + widths (C.Γ.take i)) = .int k := by
  intro p
  induction p with
  | pair p q ihp ihq =>
    intro m m' ys t us h r i hi
    obtain ⟨_, _, _, _, _, _, _, h1, h2, _⟩ := Place.lend_pair h
    rcases List.mem_append.mp hi with hi | hi
    · exact ihp h1 r i hi
    · exact ihq h2 r i hi
  | elem p j =>
    intro m m' ys t us h r i hi
    simp only [Place.parts, List.mem_singleton, Place.elem.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨a, x, lo, hi, lo', hi', h1, h2, _⟩ := Place.lend_elem h
    obtain ⟨ns, k, _, _, e3, e4, _⟩ := elem_read R h1 h2
    refine ⟨k, e3, ?_⟩
    simp only [Place.slots, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨u, _, h2, rfl⟩ := h2
    simp only [Ctx.slots, Ty.width, List.range'_one, List.cons.injEq, and_true] at h2
    rw [h2, e4]
  | _ => intro m m' ys t us _ r i hi; simp [Place.parts] at hi

theorem mem_clashes : ∀ {ps : List Place} {i j : Nat}, (i, j) ∈ clashes ps →
    ∃ p, Place.elem p i ∈ ps ∧ Place.elem p j ∈ ps
  | [], _, _, h => by simp [clashes] at h
  | p :: ps, i, j, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q, hq, h⟩ := List.mem_filterMap.mp h
      split at h <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, beq_iff_eq, reduceCtorEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨_, .head _, .tail _ hq⟩
    · obtain ⟨q, h1, h2⟩ := mem_clashes h
      exact ⟨q, .tail _ h1, .tail _ h2⟩

theorem evalArgs_before {σ σ' : Store} {m : Nat} (h : ∀ y : Nat, y < m → σ'.get y = σ.get y) : ∀ {es : List AExp},
    es.all (·.before m) = true → evalArgs σ' es = evalArgs σ es ∧ ∃ vs, evalArgs σ es = .ok vs
  | [], _ => ⟨rfl, [], rfl⟩
  | e :: es, he => by
    simp only [List.all_cons, Bool.and_eq_true] at he
    obtain ⟨h1, vs, h2⟩ := evalArgs_before h he.2
    have h3 : e.eval σ' = e.eval σ ∧ ∃ v, e.eval σ = .ok v := by
      cases e <;> simp only [AExp.before, Bool.false_eq_true, decide_eq_true_eq, false_and] at he
      · exact ⟨rfl, _, rfl⟩
      · exact ⟨by simp only [AExp.eval, h _ he.1], _, rfl⟩
    obtain ⟨h3, v, h4⟩ := h3
    exact ⟨by simp only [evalArgs, h1, h3], v :: vs, by simp only [evalArgs, h4, h2, bind, Except.bind]⟩

end Troth.Src
