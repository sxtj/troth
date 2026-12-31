/-!
# Arrays of structs as one array for each field

A small model for docs/design/ARRAYS_OF_STRUCTS.md. It isn't part of `formal/`, and nobody but its author has
reviewed it. Check it in `formal/` with `lean ../research/models/Columns.lean` (Lean 4.37.1, no Mathlib).

An element is an integer, or a struct of elements. `columns` is what the lowering would put in core variables: one array of
integers for each integer in an element.

- `columns_length`, `columns_even`: there is one for each integer, and all are as long as the array.
- `read`, `outside`, `store`, `store_field`, `fill`: what a program does to the array is what it does to each column. A store to one
  field changes only the columns of that field.
- `same`: two arrays are equal if all columns are.
- `nothing_left`: not if an element has no integer in it, because then there is no column, and the length is lost.
- `rearranged`, `not_rearranged`: columns of a rearranged array are rearranged, but not the other way around.

Left out: enums inside of elements, ranges, faults other than the bounds, and core itself.
-/

namespace Columns

inductive Ty where
  | unit
  | int
  | pair (a b : Ty)

inductive Elem where
  | unit
  | int (n : Int)
  | pair (a b : Elem)
  deriving DecidableEq

def Elem.like : Elem → Ty → Bool
  | .unit, .unit | .int _, .int => true
  | .pair v w, .pair a b => v.like a && w.like b
  | _, _ => false

/-- How many integers are in an element. -/
def Ty.width : Ty → Nat
  | .unit => 0
  | .int => 1
  | .pair a b => a.width + b.width

/-- What an index out of bounds gives in a contract. -/
def Ty.zero : Ty → Elem
  | .unit => .unit
  | .int => .int 0
  | .pair a b => .pair a.zero b.zero

def Elem.leaves : Elem → List Int
  | .unit => []
  | .int n => [n]
  | .pair a b => a.leaves ++ b.leaves

def Elem.fst : Elem → Elem | .pair a _ => a | _ => .unit
def Elem.snd : Elem → Elem | .pair _ b => b | _ => .unit
def Elem.toInt : Elem → Int | .int n => n | _ => 0

def columns : Ty → List Elem → List (List Int)
  | .unit, _ => []
  | .int, xs => [xs.map Elem.toInt]
  | .pair a b, xs => columns a (xs.map Elem.fst) ++ columns b (xs.map Elem.snd)

/-- An array of elements of this type. -/
def Fits (t : Ty) (xs : List Elem) : Prop := ∀ x ∈ xs, x.like t = true

theorem like_unit {x : Elem} (h : x.like .unit = true) : x = .unit := by cases x <;> simp_all [Elem.like]
theorem like_int {x : Elem} (h : x.like .int = true) : ∃ n, x = .int n := by cases x <;> simp_all [Elem.like]
theorem like_pair {x : Elem} {a b : Ty} (h : x.like (.pair a b) = true) :
    ∃ v w, x = .pair v w ∧ v.like a = true ∧ w.like b = true := by
  cases x <;> simp only [Elem.like, Bool.and_eq_true, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem Fits.fst {a b : Ty} {xs : List Elem} (h : Fits (.pair a b) xs) : Fits a (xs.map Elem.fst) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, w, rfl, h1, _⟩ := like_pair (h y hy)
  exact h1

theorem Fits.snd {a b : Ty} {xs : List Elem} (h : Fits (.pair a b) xs) : Fits b (xs.map Elem.snd) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨v, w, rfl, _, h2⟩ := like_pair (h y hy)
  exact h2

theorem zero_like : ∀ t : Ty, t.zero.like t = true := by
  intro t; induction t <;> simp_all [Ty.zero, Elem.like]

/-! ## Lengths -/

theorem columns_length : ∀ (t : Ty) (xs : List Elem), (columns t xs).length = t.width := by
  intro t; induction t <;> intro xs <;> simp_all [columns, Ty.width]

theorem columns_even : ∀ (t : Ty) (xs : List Elem), ∀ c ∈ columns t xs, c.length = xs.length := by
  intro t
  induction t with
  | unit => simp [columns]
  | int => simp [columns]
  | pair a b iha ihb =>
    intro xs c hc
    rcases List.mem_append.mp hc with h | h
    · simpa using iha _ c h
    · simpa using ihb _ c h

/-! ## Reading and writing -/

/-- Element `i` is element `i` of each column. An index out of bounds gives 0 in each. -/
theorem read : ∀ {t : Ty} {xs : List Elem} (i : Nat), Fits t xs →
    (columns t xs).map (·.getD i 0) = (xs.getD i t.zero).leaves := by
  intro t
  induction t with
  | unit =>
    intro xs i h
    have : (xs.getD i .unit).like .unit = true := by
      rw [List.getD_eq_getElem?_getD]
      cases hx : xs[i]? with
      | none => rfl
      | some x => exact h x (List.mem_of_getElem? hx)
    simp only [Ty.zero, like_unit this, columns, List.map_nil, Elem.leaves]
  | int =>
    intro xs i h
    simp only [columns, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_map, Ty.zero]
    cases hx : xs[i]? with
    | none => rfl
    | some x =>
      obtain ⟨n, rfl⟩ := like_int (h x (List.mem_of_getElem? hx))
      rfl
  | pair a b iha ihb =>
    intro xs i h
    rw [columns, List.map_append, iha i h.fst, ihb i h.snd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Ty.zero]
    cases hx : xs[i]? with
    | none => rfl
    | some x =>
      obtain ⟨v, w, rfl, _⟩ := like_pair (h x (List.mem_of_getElem? hx))
      rfl

/-- An index is outside of one column exactly if it is outside of the array. So reading any one of them is enough to fault. -/
theorem outside {t : Ty} {xs : List Elem} {c : List Int} (i : Nat) (h : c ∈ columns t xs) : i < c.length ↔ i < xs.length := by
  rw [columns_even t xs c h]

/-- Puts integers in the columns at `i`, one in each. -/
def put (cs : List (List Int)) (i : Nat) (ns : List Int) : List (List Int) := List.zipWith (fun c n => c.set i n) cs ns

theorem leaves_length : ∀ {t : Ty} {x : Elem}, x.like t = true → x.leaves.length = t.width := by
  intro t
  induction t with
  | unit => intro x h; rw [like_unit h]; rfl
  | int => intro x h; obtain ⟨n, rfl⟩ := like_int h; rfl
  | pair a b iha ihb =>
    intro x h
    obtain ⟨v, w, rfl, h1, h2⟩ := like_pair h
    simp [Elem.leaves, Ty.width, iha h1, ihb h2]

theorem store : ∀ {t : Ty} {xs : List Elem} {x : Elem} (i : Nat), x.like t = true →
    columns t (xs.set i x) = put (columns t xs) i x.leaves := by
  intro t
  induction t with
  | unit => intro xs x i h; rw [like_unit h]; rfl
  | int => intro xs x i h; obtain ⟨n, rfl⟩ := like_int h; simp [columns, put, Elem.leaves, Elem.toInt, List.map_set]
  | pair a b iha ihb =>
    intro xs x i h
    obtain ⟨v, w, rfl, h1, h2⟩ := like_pair h
    simp only [columns, List.map_set, Elem.fst, Elem.snd, iha i h1, ihb i h2, put, Elem.leaves]
    rw [List.zipWith_append (by rw [columns_length, leaves_length h1])]

/-- `a[i].x = v`, where `x` is the first part of the struct: the other columns aren't touched. -/
theorem store_field {a b : Ty} {xs : List Elem} {v : Elem} (i : Nat) (hv : v.like a = true) :
    columns (.pair a b) (xs.set i (.pair v (xs.getD i (Ty.pair a b).zero).snd)) =
      put (columns a (xs.map Elem.fst)) i v.leaves ++ columns b (xs.map Elem.snd) := by
  simp only [columns, List.map_set, Elem.fst, Elem.snd, store i hv]
  congr 2
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_set, List.length_map, List.getElem?_map, List.getD_eq_getElem?_getD]
  split
  · next e =>
    subst e
    split
    · next hi => simp [List.getElem?_eq_getElem hi]; rfl
    · next hi => simp [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
  · rfl

theorem fill : ∀ {t : Ty} {x : Elem} (n : Nat), x.like t = true →
    columns t (List.replicate n x) = x.leaves.map (List.replicate n) := by
  intro t
  induction t with
  | unit => intro x n h; rw [like_unit h]; rfl
  | int => intro x n h; obtain ⟨k, rfl⟩ := like_int h; simp [columns, Elem.leaves, Elem.toInt]
  | pair a b iha ihb =>
    intro x n h
    obtain ⟨v, w, rfl, h1, h2⟩ := like_pair h
    simp [columns, Elem.leaves, Elem.fst, Elem.snd, iha n h1, ihb n h2]

/-! ## Equality -/

theorem leaves_same : ∀ {t : Ty} {x y : Elem}, x.like t = true → y.like t = true → x.leaves = y.leaves → x = y := by
  intro t
  induction t with
  | unit => intro x y hx hy _; rw [like_unit hx, like_unit hy]
  | int =>
    intro x y hx hy h
    obtain ⟨n, rfl⟩ := like_int hx
    obtain ⟨m, rfl⟩ := like_int hy
    simpa [Elem.leaves] using h
  | pair a b iha ihb =>
    intro x y hx hy h
    obtain ⟨v, w, rfl, h1, h2⟩ := like_pair hx
    obtain ⟨v', w', rfl, h3, h4⟩ := like_pair hy
    obtain ⟨e1, e2⟩ := List.append_inj h (by rw [leaves_length h1, leaves_length h3])
    rw [iha h1 h3 e1, ihb h2 h4 e2]

theorem same {t : Ty} {xs ys : List Elem} (hw : 0 < t.width) (hx : Fits t xs) (hy : Fits t ys) :
    columns t xs = columns t ys ↔ xs = ys := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  -- There is a column, and it knows the length.
  have hl : xs.length = ys.length := by
    cases hc : columns t xs with
    | nil => rw [← columns_length t xs, hc] at hw; simp at hw
    | cons c cs =>
      have h1 := columns_even t xs c (by simp [hc])
      have h2 := columns_even t ys c (by simp [← h, hc])
      omega
  apply List.ext_getElem hl
  intro i h1 h2
  have e : (xs.getD i t.zero).leaves = (ys.getD i t.zero).leaves := by rw [← read i hx, ← read i hy, h]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] at e
  exact leaves_same (hx _ (List.getElem_mem h1)) (hy _ (List.getElem_mem h2)) e

theorem nothing_left : columns .unit [.unit] = columns .unit [] ∧ [Elem.unit] ≠ [] := by simp [columns]

/-! ## Rearranging -/

theorem rearranged : ∀ {t : Ty} {xs ys : List Elem}, xs.Perm ys →
    ∀ k : Nat, ((columns t xs).getD k []).Perm ((columns t ys).getD k []) := by
  intro t
  induction t with
  | unit => intro xs ys _ k; simp [columns]
  | int =>
    intro xs ys h k
    cases k with
    | zero => simpa [columns] using h.map Elem.toInt
    | succ k => simp [columns]
  | pair a b iha ihb =>
    intro xs ys h k
    simp only [columns, List.getD_eq_getElem?_getD]
    by_cases hk : k < a.width
    · rw [List.getElem?_append_left (by rwa [columns_length]), List.getElem?_append_left (by rwa [columns_length])]
      simpa only [List.getD_eq_getElem?_getD] using iha (h.map Elem.fst) k
    · rw [List.getElem?_append_right (by rw [columns_length]; omega), List.getElem?_append_right (by rw [columns_length]; omega),
        columns_length, columns_length]
      simpa only [List.getD_eq_getElem?_getD] using ihb (h.map Elem.snd) (k - a.width)

/-- Two orders that swapped their quantities. -/
def one : List Elem := [.pair (.int 1) (.int 1), .pair (.int 2) (.int 2)]
def two : List Elem := [.pair (.int 1) (.int 2), .pair (.int 2) (.int 1)]

theorem not_rearranged : (columns (.pair .int .int) one).map (·.isPerm [1, 2]) = [true, true] ∧
    (columns (.pair .int .int) two).map (·.isPerm [1, 2]) = [true, true] ∧ ¬ one.Perm two := by decide

end Columns

#print axioms Columns.same
#print axioms Columns.read
#print axioms Columns.store_field
#print axioms Columns.rearranged
#print axioms Columns.not_rearranged
