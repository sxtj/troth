import Troth.Lower

/-!
# Columns

An array of structs is one array in core for each integer in a struct. `cols` gives them, and `rowsOf` puts the array
together again. That works because the columns are equally long, `Even`.
-/

namespace Troth.Src

/-- The tag, for a sum. -/
def Elem.toInt : Elem → Int
  | .int n => n
  | .inr _ => 1
  | _ => 0

/-- The first component, or what is in a left value. -/
def Elem.fst : Elem → Elem
  | .pair a _ | .inl a => a
  | _ => .unit

/-- The second component, or what is in a right value. -/
def Elem.snd : Elem → Elem
  | .pair _ b | .inr b => b
  | _ => .unit

/-- Has the type, except for ranges. -/
def Elem.like : Elem → Ty → Bool
  | .unit, .unit | .int _, .int _ _ => true
  | .pair v w, .pair a b => v.like a && w.like b
  | .inl v, .sum a _ => v.like a
  | .inr w, .sum _ b => w.like b
  | _, _ => false

/-- The integers of an element of type `t`. Those of the side of a sum that isn't there are 0. -/
def Elem.ints : Ty → Elem → List Int
  | .unit, _ => []
  | .int _ _, x | .arr _ _, x => [x.toInt]
  | .pair a b, x => ints a x.fst ++ ints b x.snd
  | .sum a b, x => x.toInt :: (ints a x.fst ++ ints b x.snd)
  | .rows t, x => ints t x

/-- One array for each part of the type `t`, as in `Elem.ints`. Only a flat type has elements. -/
def cols : Ty → List Elem → List (List Int)
  | .unit, _ => []
  | .int _ _, xs | .arr _ _, xs => [xs.map Elem.toInt]
  | .pair a b, xs => cols a (xs.map Elem.fst) ++ cols b (xs.map Elem.snd)
  | .sum a b, xs => xs.map Elem.toInt :: (cols a (xs.map Elem.fst) ++ cols b (xs.map Elem.snd))
  | .rows t, xs => cols t xs

/-- The element of type `t` with these integers. -/
def Elem.ofInts : Ty → List Int → Elem
  | .int _ _, n :: _ => .int n
  | .pair a b, ns => .pair (ofInts a (ns.take a.width)) (ofInts b (ns.drop a.width))
  | .sum a b, n :: ns => if n = 0 then .inl (ofInts a (ns.take a.width)) else .inr (ofInts b (ns.drop a.width))
  | _, _ => .unit

/-- The array with these columns. The first one says how long it is. -/
def rowsOf (t : Ty) (cs : List (List Int)) : List Elem :=
  (List.range (cs.headD []).length).map fun i => .ofInts t (cs.map (·.getD i 0))

/-! ## Elements -/

theorem Elem.like_pair {x : Elem} {a b : Ty} (h : x.like (.pair a b) = true) :
    ∃ v w, x = .pair v w ∧ v.like a = true ∧ w.like b = true := by
  cases x <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem Elem.ints_length : ∀ {t : Ty} {x : Elem}, (ints t x).length = t.width := by
  intro t
  induction t with
  | pair a b iha ihb | sum a b iha ihb => intro x; simp only [Elem.ints, List.length_cons, List.length_append, iha, ihb, Ty.width]
  | rows t ih => intro x; exact ih
  | _ => intro x; rfl

theorem Elem.ofInts_ints {x : Elem} : ∀ {t : Ty}, x.like t = true → ofInts t (ints t x) = x := by
  induction x with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    next s t =>
    have hl := Elem.ints_length (t := s) (x := a)
    simp only [Elem.ints, Elem.ofInts, Elem.fst, Elem.snd, ← hl, List.take_left, List.drop_left]
    rw [iha h.1, ihb h.2]
  | inl a ih =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.false_eq_true] at h
    next s t =>
    have hl := Elem.ints_length (t := s) (x := a)
    simp only [Elem.ints, Elem.ofInts, Elem.toInt, Elem.fst, Elem.snd, ite_true, ← hl, List.take_left]
    rw [ih h]
  | inr b ih =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.false_eq_true] at h
    next s t =>
    have hl := Elem.ints_length (t := s) (x := .unit)
    simp only [Elem.ints, Elem.ofInts, Elem.toInt, Elem.fst, Elem.snd, ← hl, List.drop_left]
    rw [ih h]
    rfl
  | _ => intro t h; cases t <;> simp_all [Elem.like, Elem.ints, Elem.ofInts, Elem.toInt]

theorem Ty.like_flat {s : Ty} : ∀ {t : Ty}, s.like t = true → s.flat = t.flat := by
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.flat, iha h.1, ihb h.2]
  | _ => intro t h; cases t <;> simp_all [Ty.like, Ty.flat]

theorem Ty.like_width {s : Ty} : ∀ {t : Ty}, s.like t = true → s.width = t.width := by
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.width, iha h.1, ihb h.2]
  | rows a ih => intro t h; cases t <;> simp only [Ty.like, Bool.false_eq_true] at h; simp only [Ty.width]; exact ih h
  | _ => intro t h; cases t <;> simp_all [Ty.like, Ty.width]

theorem Elem.like_like {x : Elem} : ∀ {s t : Ty}, x.like s = true → s.like t = true → x.like t = true := by
  induction x with
  | pair a b iha ihb =>
    intro s t h h'
    cases s <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    simp only [Elem.like, iha h.1 h'.1, ihb h.2 h'.2, Bool.and_self]
  | inl a ih | inr a ih =>
    intro s t h h'
    cases s <;> simp only [Elem.like, Bool.false_eq_true] at h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h'
    first | exact ih h h'.1 | exact ih h h'.2
  | _ => intro s t h h'; cases s <;> cases t <;> simp_all [Elem.like, Ty.like]

theorem Elem.ofInts_like : ∀ {s t : Ty} {ns : List Int}, s.like t = true → ofInts s ns = ofInts t ns := by
  intro s
  induction s with
  | pair a b iha ihb =>
    intro t ns h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Elem.ofInts, iha h.1, ihb h.2, Ty.like_width h.1]
  | sum a b iha ihb =>
    intro t ns h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    cases ns with
    | nil => rfl
    | cons n ns => simp only [Elem.ofInts, iha h.1, ihb h.2, Ty.like_width h.1]
  | int => intro t ns h; cases t <;> simp only [Ty.like, Bool.false_eq_true] at h; cases ns <;> rfl
  | _ => intro t ns h; cases t <;> simp_all [Ty.like, Elem.ofInts]

theorem Elem.ofInts_zero : ∀ {t : Ty} {ns : List Int}, t.flat = true → ns.length = t.width → (∀ n ∈ ns, n = 0) →
    ofInts t ns = t.zero := by
  intro t
  induction t with
  | unit => intro ns _ _ _; rfl
  | int lo hi =>
    intro ns _ h h0
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp h
    rw [h0 n (.head _)]
    rfl
  | pair a b iha ihb =>
    intro ns hf h h0
    simp only [Ty.flat, Bool.and_eq_true] at hf
    simp only [Ty.width] at h
    rw [Elem.ofInts, Ty.zero, iha hf.1 (by rw [List.length_take]; omega) fun n hn => h0 n (List.mem_of_mem_take hn),
      ihb hf.2 (by rw [List.length_drop]; omega) fun n hn => h0 n (List.mem_of_mem_drop hn)]
  | sum a b iha _ =>
    intro ns hf h h0
    simp only [Ty.flat, Bool.and_eq_true] at hf
    simp only [Ty.width] at h
    cases ns with
    | nil => simp at h
    | cons n ns =>
      simp only [List.length_cons] at h
      rw [Elem.ofInts, h0 n (.head _), ite_eq_left rfl, Ty.zero,
        iha hf.1 (by rw [List.length_take]; omega) fun n hn => h0 n (.tail _ (List.mem_of_mem_take hn))]
  | _ => intro ns hf; simp [Ty.flat] at hf

/-! ## Columns of an array -/

theorem cols_count : ∀ {t : Ty} {xs : List Elem}, (cols t xs).length = t.width := by
  intro t
  induction t with
  | pair a b iha ihb | sum a b iha ihb => intro xs; simp only [cols, List.length_cons, List.length_append, iha, ihb, Ty.width]
  | rows t ih => intro xs; exact ih
  | _ => intro xs; rfl

theorem cols_like : ∀ {s t : Ty} {xs : List Elem}, s.like t = true → cols s xs = cols t xs := by
  intro s
  induction s with
  | pair a b iha ihb | sum a b iha ihb =>
    intro t xs h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [cols, iha h.1, ihb h.2]
  | rows a ih => intro t xs h; cases t <;> simp only [Ty.like, Bool.false_eq_true] at h; simp only [cols]; exact ih h
  | _ => intro t xs h; cases t <;> simp_all [Ty.like, cols]

theorem cols_length : ∀ {t : Ty} {xs : List Elem} {c : List Int}, c ∈ cols t xs → c.length = xs.length := by
  intro t
  induction t with
  | unit => intro xs c h; simp [cols] at h
  | int | arr => intro xs c h; simp only [cols, List.mem_singleton] at h; simp [h]
  | pair a b iha ihb =>
    intro xs c h
    rcases List.mem_append.mp h with h | h
    · simpa using iha h
    · simpa using ihb h
  | sum a b iha ihb =>
    intro xs c h
    simp only [cols, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp
    · simpa using iha h
    · simpa using ihb h
  | rows t ih => intro xs c h; exact ih h

/-- The integers of element `i` are the ones at `i` in the columns. -/
theorem cols_at : ∀ {t : Ty} {xs : List Elem} {i : Nat} {x : Elem}, xs[i]? = some x →
    (cols t xs).map (·.getD i 0) = x.ints t := by
  intro t
  induction t with
  | unit => intro xs i x _; rfl
  | int | arr => intro xs i x h; simp [cols, Elem.ints, List.getD_eq_getElem?_getD, h]
  | pair a b iha ihb =>
    intro xs i x h
    rw [cols, List.map_append, Elem.ints, iha (x := x.fst) (by simp [h]), ihb (x := x.snd) (by simp [h])]
  | sum a b iha ihb =>
    intro xs i x h
    rw [cols, List.map_cons, List.map_append, Elem.ints, iha (x := x.fst) (by simp [h]), ihb (x := x.snd) (by simp [h])]
    simp [List.getD_eq_getElem?_getD, h]
  | rows t ih => intro xs i x h; exact ih h

/-- Columns of the same length are the same if they agree at every index. -/
theorem cols_ext : ∀ {cs ds : List (List Int)} {n : Nat}, cs.length = ds.length → (∀ c ∈ cs, c.length = n) →
    (∀ d ∈ ds, d.length = n) → (∀ i, i < n → cs.map (·.getD i 0) = ds.map (·.getD i 0)) → cs = ds
  | [], [], _, _, _, _, _ => rfl
  | c :: cs, d :: ds, n, hl, hc, hd, h => by
    congr 1
    · refine List.ext_getElem ((hc c (.head _)).trans (hd d (.head _)).symm) fun i h1 h2 => ?_
      have := h i (by rw [← hc c (.head _)]; exact h1)
      simp only [List.map_cons, List.cons.injEq] at this
      simpa [List.getD_eq_getElem?_getD, h1, h2] using this.1
    · refine cols_ext (by simpa using hl) (fun e he => hc e (.tail _ he)) (fun e he => hd e (.tail _ he)) fun i hi => ?_
      have := h i hi
      simp only [List.map_cons, List.cons.injEq] at this
      exact this.2

theorem rowsOf_length {t : Ty} {cs : List (List Int)} : (rowsOf t cs).length = (cs.headD []).length := by
  simp [rowsOf]

theorem rowsOf_get {t : Ty} {cs : List (List Int)} {i : Nat} (h : i < (cs.headD []).length) :
    (rowsOf t cs)[i]? = some (.ofInts t (cs.map (·.getD i 0))) := by
  rw [rowsOf, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The array has elements of type `t`, and the length of an array without columns isn't lost. -/
def Rows (t : Ty) (xs : List Elem) : Prop := (∀ x ∈ xs, x.like t = true) ∧ (t.width ≠ 0 ∨ xs = [])

/-- The columns say everything about the array. -/
theorem rowsOf_cols {t : Ty} {xs : List Elem} (h : Rows t xs) : rowsOf t (cols t xs) = xs := by
  obtain ⟨h, hw⟩ := h
  have hl : ((cols t xs).headD []).length = xs.length := by
    cases hc : cols t xs with
    | nil =>
      have := cols_count (t := t) (xs := xs)
      rw [hc] at this
      rcases hw with hw | rfl
      · exact absurd this.symm hw
      · rfl
    | cons c cs => exact cols_length (t := t) (by rw [hc]; exact .head _)
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < xs.length
  · rw [rowsOf_get (hl ▸ hi), cols_at (List.getElem?_eq_getElem hi), Elem.ofInts_ints (h _ (List.getElem_mem hi)),
      List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by rw [rowsOf_length, hl]; omega), List.getElem?_eq_none (by omega)]

/-- Arrays are equal if their columns are. -/
theorem cols_inj {t u : Ty} {xs ys : List Elem} (hl : t.like u = true) (hx : Rows t xs) (hy : Rows u ys) :
    cols t xs = cols u ys ↔ xs = ys := by
  constructor
  · intro h
    calc xs = rowsOf t (cols t xs) := (rowsOf_cols hx).symm
      _ = rowsOf t (cols u ys) := by rw [h]
      _ = rowsOf u (cols u ys) := by simp only [rowsOf, Elem.ofInts_like hl]
      _ = ys := rowsOf_cols hy
  · rintro rfl
    exact cols_like hl

/-- An array with one column is rearranged if the column is. -/
theorem columnRows_one {xs ys : List Int} : (columnRows [xs]).Perm (columnRows [ys]) ↔ xs.Perm ys := by
  have one : ∀ xs : List Int, columnRows [xs] = xs.map ([·]) := by
    intro xs
    refine List.ext_getElem (by simp [columnRows]) fun i h1 h2 => ?_
    have h : i < xs.length := by simpa using h2
    simp [columnRows, h]
  rw [one, one]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  simpa [Function.comp_def] using h.map (·.headD 0)

/-- Rearranging the rows of the columns rearranges the elements. -/
theorem cols_perm {t u : Ty} {xs ys : List Elem} (hl : t.like u = true) (hx : Rows t xs) (hy : Rows u ys) :
    (columnRows (cols t xs)).Perm (columnRows (cols u ys)) ↔ xs.Perm ys := by
  have put : ∀ {t : Ty} {cs : List (List Int)}, rowsOf t cs = (columnRows cs).map (Elem.ofInts t) := by
    intro t cs; simp only [rowsOf, columnRows, List.map_map, Function.comp_def]
  have take : ∀ {t : Ty} {xs : List Elem}, Rows t xs → columnRows (cols t xs) = xs.map (Elem.ints t) := by
    intro t xs h
    have hn : ((cols t xs).headD []).length = xs.length := by
      rw [← rowsOf_length (t := t), rowsOf_cols h]
    refine List.ext_getElem (by rw [columnRows, List.length_map, List.length_range, hn, List.length_map]) fun i h1 h2 => ?_
    have hi : i < xs.length := by simpa using h2
    simp only [columnRows, List.getElem_map, List.getElem_range]
    exact cols_at (List.getElem?_eq_getElem hi)
  constructor
  · intro h
    have h := h.map (Elem.ofInts t)
    rwa [← put, ← put, rowsOf_cols hx, show rowsOf t (cols u ys) = rowsOf u (cols u ys) by simp only [rowsOf, Elem.ofInts_like hl],
      rowsOf_cols hy] at h
  · intro h
    have hx' : Rows t ys := ⟨fun y hy => hx.1 y (h.mem_iff.mpr hy), hx.2.imp id fun e => by subst e; exact h.nil_eq.symm⟩
    rw [← cols_like (xs := ys) hl, take hx, take hx']
    exact h.map _

/-- An element in a specification, also outside the array. -/
theorem cols_row {t u : Ty} {xs : List Elem} {k : Int} (hl : t.like u = true) (hf : t.flat = true) (hx : ∀ x ∈ xs, x.like u = true) :
    (rowAt xs k).getD t.zero = .ofInts t ((cols u xs).map (getI · k)) := by
  have zero : (∀ c ∈ cols u xs, getI c k = 0) → t.zero = .ofInts t ((cols u xs).map (getI · k)) := by
    intro h
    refine (Elem.ofInts_zero hf (by rw [List.length_map, cols_count, Ty.like_width hl]) fun n hn => ?_).symm
    obtain ⟨c, h1, rfl⟩ := List.mem_map.mp hn
    exact h c h1
  unfold rowAt
  by_cases hk : k < 0
  · simp only [hk, ite_true, Option.getD_none]
    exact zero fun c _ => by simp [getI, hk]
  · simp only [hk, ite_false]
    cases h : xs[k.toNat]? with
    | some x =>
      simp only [Option.getD_some, getI, hk, ite_false]
      rw [cols_at h, Elem.ofInts_like hl, Elem.ofInts_ints (hx x (List.mem_of_getElem? h))]
    | none =>
      refine zero fun c h' => ?_
      simp only [getI, hk, ite_false, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by rw [cols_length h']; exact List.getElem?_eq_none_iff.mp h)]
      rfl

/-! ## Filling and storing -/

theorem cols_replicate {t : Ty} {x : Elem} {n : Nat} :
    cols t (List.replicate n x) = (x.ints t).map (List.replicate n ·) := by
  refine cols_ext (n := n) (by rw [cols_count, List.length_map, Elem.ints_length])
    (fun c hc => by simpa using cols_length hc) (fun d hd => ?_) fun i hi => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
    simp
  · rw [cols_at (x := x) (by simp [hi])]
    simp [Function.comp_def, List.getD_eq_getElem?_getD, hi]

/-- Element `i` of each column gets a new value. -/
def setCols (cs : List (List Int)) (i : Nat) (ns : List Int) : List (List Int) := List.zipWith (fun c n => c.set i n) cs ns

theorem setCols_same : ∀ {cs : List (List Int)} {i : Nat}, setCols cs i (cs.map (·.getD i 0)) = cs
  | [], _ => rfl
  | c :: cs, i => by
    simp only [setCols, List.map_cons, List.zipWith_cons_cons]
    congr 1
    · refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      rw [List.getElem_set]
      split
      · next h => subst h; simp [List.getD_eq_getElem?_getD, h2]
      · rfl
    · exact setCols_same

theorem setCols_at : ∀ {cs : List (List Int)} {ns : List Int} {i j n : Nat}, cs.length = ns.length → (∀ c ∈ cs, c.length = n) →
    j < n → (setCols cs i ns).map (·.getD j 0) = if i = j then ns else cs.map (·.getD j 0)
  | [], [], _, _, _, _, _, _ => by simp [setCols]
  | c :: cs, m :: ns, i, j, n, hl, hc, hj => by
    have ih := setCols_at (cs := cs) (ns := ns) (i := i) (j := j) (by simpa using hl) (fun d hd => hc d (.tail _ hd)) hj
    have := hc c (.head _)
    simp only [setCols] at ih
    simp only [setCols, List.zipWith_cons_cons, List.map_cons, ih]
    split
    · next h => subst h; simp [List.getD_eq_getElem?_getD, this, hj]
    · next h => simp [List.getD_eq_getElem?_getD, h]

theorem cols_set {t : Ty} {xs : List Elem} {i : Nat} {y : Elem} :
    cols t (xs.set i y) = setCols (cols t xs) i (y.ints t) := by
  have hl : (cols t xs).length = (y.ints t).length := by rw [cols_count, Elem.ints_length]
  refine cols_ext (n := xs.length) (by simp [setCols, cols_count, ← hl]) (fun c hc => by simpa using cols_length hc)
    (fun d hd => ?_) fun j hj => ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    simp only [setCols, List.getElem_zipWith, List.length_set]
    exact cols_length (List.getElem_mem _)
  · rw [setCols_at hl (fun c => cols_length) hj]
    split
    · next e => subst e; exact cols_at (by simp [hj])
    · next e =>
      rw [cols_at (x := xs[j]) (by simp [e, hj]), cols_at (List.getElem?_eq_getElem hj)]

end Troth.Src
