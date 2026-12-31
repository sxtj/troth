import Troth.Lower

/-!
# Columns

An array of structs is one array in core for each integer in a struct. `cols` gives them, and `rowsOf` puts the array
together again. That works because the columns are equally long, `Even`.
-/

namespace Troth.Src

def Elem.toInt : Elem → Int
  | .int n => n
  | _ => 0

def Elem.fst : Elem → Elem
  | .pair a _ => a
  | _ => .unit

def Elem.snd : Elem → Elem
  | .pair _ b => b
  | _ => .unit

/-- Has the type, except for ranges. -/
def Elem.like : Elem → Ty → Bool
  | .unit, .unit | .int _, .int _ _ => true
  | .pair v w, .pair a b => v.like a && w.like b
  | _, _ => false

def Elem.ints : Elem → List Int
  | .unit => []
  | .int n => [n]
  | .pair a b => a.ints ++ b.ints

/-- One array for each part of the type `t`. Only a flat type has elements. -/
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
  | _, _ => .unit

/-- The array with these columns. The first one says how long it is. -/
def rowsOf (t : Ty) (cs : List (List Int)) : List Elem :=
  (List.range (cs.headD []).length).map fun i => .ofInts t (cs.map (·.getD i 0))

/-- All are as long as the first. -/
def Even (cs : List (List Int)) : Prop := ∀ c ∈ cs, c.length = (cs.headD []).length

/-! ## Elements -/

theorem Elem.like_pair {x : Elem} {a b : Ty} (h : x.like (.pair a b) = true) :
    ∃ v w, x = .pair v w ∧ v.like a = true ∧ w.like b = true := by
  cases x <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem Elem.like_flat {x : Elem} : ∀ {t : Ty}, x.like t = true → t.flat = true := by
  induction x with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Ty.flat, iha h.1, ihb h.2, Bool.and_self]
  | _ => intro t h; cases t <;> simp_all [Elem.like, Ty.flat]

theorem Elem.ints_length {x : Elem} : ∀ {t : Ty}, x.like t = true → x.ints.length = t.width := by
  induction x with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Elem.ints, List.length_append, iha h.1, ihb h.2, Ty.width]
  | _ => intro t h; cases t <;> simp_all [Elem.like, Elem.ints, Ty.width]

theorem Elem.ofInts_ints {x : Elem} : ∀ {t : Ty}, x.like t = true → ofInts t x.ints = x := by
  induction x with
  | pair a b iha ihb =>
    intro t h
    cases t <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Elem.ints, Elem.ofInts, ← Elem.ints_length h.1, List.take_left, List.drop_left, iha h.1, ihb h.2]
  | _ => intro t h; cases t <;> simp_all [Elem.like, Elem.ints, Elem.ofInts]

theorem Elem.ints_ofInts : ∀ {t : Ty} {ns : List Int}, t.flat = true → ns.length = t.width → (ofInts t ns).ints = ns := by
  intro t
  induction t with
  | unit => intro ns _ h; simp_all [Ty.width, Elem.ofInts, Elem.ints]
  | int lo hi =>
    intro ns _ h
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp h
    rfl
  | pair a b iha ihb =>
    intro ns hf h
    simp only [Ty.flat, Bool.and_eq_true] at hf
    simp only [Ty.width] at h
    simp only [Elem.ofInts, Elem.ints, iha hf.1 (show (ns.take a.width).length = _ by rw [List.length_take]; omega),
      ihb hf.2 (show (ns.drop a.width).length = _ by rw [List.length_drop]; omega), List.take_append_drop]
  | _ => intro ns hf; simp [Ty.flat] at hf

theorem Ty.like_flat {s : Ty} : ∀ {t : Ty}, s.like t = true → s.flat = t.flat := by
  induction s with
  | pair a b iha ihb =>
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
  | _ => intro s t h h'; cases s <;> cases t <;> simp_all [Elem.like, Ty.like]

theorem Elem.ofInts_like : ∀ {s t : Ty} {ns : List Int}, s.like t = true → ofInts s ns = ofInts t ns := by
  intro s
  induction s with
  | pair a b iha ihb =>
    intro t ns h
    cases t <;> simp only [Ty.like, Bool.and_eq_true, Bool.false_eq_true] at h
    simp only [Elem.ofInts, iha h.1, ihb h.2, Ty.like_width h.1]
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
  | _ => intro ns hf; simp [Ty.flat] at hf

/-! ## Columns of an array -/

theorem cols_count : ∀ {t : Ty} {xs : List Elem}, (cols t xs).length = t.width := by
  intro t
  induction t with
  | pair a b iha ihb | sum a b iha ihb => intro xs; simp only [cols, List.length_cons, List.length_append, iha, ihb, Ty.width]
  | rows t ih => intro xs; exact ih
  | _ => intro xs; rfl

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

theorem headD_length {cs : List (List Int)} {n : Nat} (h : ∀ c ∈ cs, c.length = n) (h0 : cs ≠ []) :
    (cs.headD []).length = n := by
  cases cs with
  | nil => exact absurd rfl h0
  | cons c cs => exact h c (.head _)

theorem Even.of {cs : List (List Int)} {n : Nat} (h : ∀ c ∈ cs, c.length = n) : Even cs := by
  intro c hc
  rw [h c hc, headD_length h (List.ne_nil_of_mem hc)]

theorem cols_even {t : Ty} {xs : List Elem} : Even (cols t xs) := .of fun _ => cols_length

/-- The integers of element `i` are the ones at `i` in the columns. -/
theorem cols_at : ∀ {t : Ty} {xs : List Elem} {i : Nat} {x : Elem}, (∀ y ∈ xs, y.like t = true) → xs[i]? = some x →
    (cols t xs).map (·.getD i 0) = x.ints := by
  intro t
  induction t with
  | pair a b iha ihb =>
    intro xs i x h hi
    obtain ⟨v, w, rfl, _, _⟩ := Elem.like_pair (h x (List.mem_of_getElem? hi))
    rw [cols, List.map_append, Elem.ints]
    congr 1
    · refine iha (fun y hy => ?_) (by simp [hi, Elem.fst])
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, _, rfl, h1, _⟩ := Elem.like_pair (h z hz)
      exact h1
    · refine ihb (fun y hy => ?_) (by simp [hi, Elem.snd])
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      obtain ⟨_, _, rfl, _, h2⟩ := Elem.like_pair (h z hz)
      exact h2
  | unit =>
    intro xs i x h hi
    have := h x (List.mem_of_getElem? hi)
    cases x <;> simp_all [Elem.like, cols, Elem.ints]
  | int lo hi =>
    intro xs i x h hi
    have := h x (List.mem_of_getElem? hi)
    cases x <;> simp_all [Elem.like, cols, Elem.ints, Elem.toInt]
  | _ =>
    intro xs i x h hi
    have := h x (List.mem_of_getElem? hi)
    cases x <;> simp [Elem.like] at this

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

/-- The columns say everything about the array. -/
theorem rowsOf_cols {t : Ty} {xs : List Elem} (h : ∀ x ∈ xs, x.like t = true) (hw : t.width ≠ 0 ∨ xs = []) :
    rowsOf t (cols t xs) = xs := by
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
  · rw [rowsOf_get (hl ▸ hi), cols_at h (List.getElem?_eq_getElem hi), Elem.ofInts_ints (h _ (List.getElem_mem hi)),
      List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by rw [rowsOf_length, hl]; omega), List.getElem?_eq_none (by omega)]

/-- Arrays are equal if their columns are. For columns of different lengths, that isn't so. -/
theorem rowsOf_inj {t u : Ty} {cs ds : List (List Int)} (hl : t.like u = true) (hf : t.flat = true) (hc : cs.length = t.width)
    (hd : ds.length = u.width) (ec : Even cs) (ed : Even ds) : rowsOf t cs = rowsOf u ds ↔ cs = ds := by
  constructor
  · intro h
    have hn : (cs.headD []).length = (ds.headD []).length := by
      simpa only [rowsOf_length] using congrArg List.length h
    refine cols_ext (by rw [hc, hd, Ty.like_width hl]) ec (fun d h' => (ed d h').trans hn.symm) fun i hi => ?_
    have := congrArg (·[i]?) h
    simp only [rowsOf_get hi, rowsOf_get (hn ▸ hi), Option.some.injEq] at this
    rw [← Elem.ofInts_like hl] at this
    rw [← Elem.ints_ofInts hf (show (cs.map (·.getD i 0)).length = _ by simp [hc]), this,
      Elem.ints_ofInts hf (by simp [hd, Ty.like_width hl])]
  · rintro rfl
    simp only [rowsOf, Elem.ofInts_like hl]

/-- An element in a specification, also outside the array. -/
theorem rowsOf_at {t u : Ty} {cs : List (List Int)} {k : Int} (hl : t.like u = true) (hf : t.flat = true)
    (hc : cs.length = u.width) (he : Even cs) :
    (rowAt (rowsOf u cs) k).getD t.zero = .ofInts t (cs.map (getI · k)) := by
  have zero : (∀ c ∈ cs, getI c k = 0) → t.zero = .ofInts t (cs.map (getI · k)) := by
    intro h
    refine (Elem.ofInts_zero hf (by rw [List.length_map, hc, Ty.like_width hl]) fun n hn => ?_).symm
    obtain ⟨c, h1, rfl⟩ := List.mem_map.mp hn
    exact h c h1
  unfold rowAt
  by_cases hk : k < 0
  · simp only [hk, ite_true, Option.getD_none]
    exact zero fun c _ => by simp [getI, hk]
  · simp only [hk, ite_false]
    by_cases h : k.toNat < (cs.headD []).length
    · rw [rowsOf_get h, Option.getD_some, Elem.ofInts_like hl]
      simp only [getI, hk, ite_false]
    · rw [List.getElem?_eq_none (by rw [rowsOf_length]; omega), Option.getD_none]
      exact zero fun c h' => by
        simp only [getI, hk, ite_false, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none (by rw [he c h']; omega)]
        rfl

/-! ## Filling and storing -/

theorem cols_replicate {t : Ty} {x : Elem} {n : Nat} (h : x.like t = true) :
    cols t (List.replicate n x) = x.ints.map (List.replicate n ·) := by
  refine cols_ext (n := n) (by rw [cols_count, List.length_map, Elem.ints_length h])
    (fun c hc => by simpa using cols_length hc) (fun d hd => ?_) fun i hi => ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
    simp
  · rw [cols_at (x := x) (fun y hy => by rw [List.eq_of_mem_replicate hy, h]) (by simp [hi])]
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

theorem cols_set {t : Ty} {xs : List Elem} {i : Nat} {y : Elem} (h : ∀ x ∈ xs, x.like t = true) (hy : y.like t = true) :
    cols t (xs.set i y) = setCols (cols t xs) i y.ints := by
  have hl : (cols t xs).length = y.ints.length := by rw [cols_count, Elem.ints_length hy]
  have h' : ∀ x ∈ xs.set i y, x.like t = true := fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hy
  refine cols_ext (n := xs.length) (by simp [setCols, cols_count, ← hl]) (fun c hc => by simpa using cols_length hc)
    (fun d hd => ?_) fun j hj => ?_
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd
    simp only [setCols, List.getElem_zipWith, List.length_set]
    exact cols_length (List.getElem_mem _)
  · rw [setCols_at hl (fun c => cols_length) hj]
    split
    · next e => subst e; exact cols_at h' (by simp [hj])
    · next e =>
      rw [cols_at h' (x := xs[j]) (by simp [e, hj]), cols_at h (List.getElem?_eq_getElem hj)]

end Troth.Src
