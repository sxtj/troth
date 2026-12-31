/-! An index array that names each element of `bs` once, and says where the elements of `as` are, shows that `as` is a permutation. -/
theorem nodup_bound : ∀ (n : Nat) (p : List Nat), p.Nodup → (∀ x ∈ p, x < n) → p.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x (.head _)) (Nat.not_lt_zero x)
  | n + 1, p, hd, h => by
    have := nodup_bound n (p.erase n) (hd.erase n) fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have : x ≠ n := fun e => (hd.not_mem_erase (e ▸ hx))
      omega
    have := @List.length_erase _ _ _ n p
    split at this <;> omega

theorem perm_range : ∀ (n : Nat) (p : List Nat), p.Nodup → (∀ x ∈ p, x < n) → p.length = n → p.Perm (List.range n)
  | 0, p, _, _, hl => by simp [List.length_eq_zero_iff.mp hl]
  | n + 1, p, hd, h, hl => by
    have low : ∀ x ∈ p.erase n, x < n := fun x hx => by
      have := h x (List.mem_of_mem_erase hx)
      have : x ≠ n := fun e => (hd.not_mem_erase (e ▸ hx))
      omega
    have hn : n ∈ p := Decidable.byContradiction fun hn => by
      have := nodup_bound n _ (hd.erase n) low
      rw [List.erase_of_not_mem hn] at this; omega
    have ih := perm_range n (p.erase n) (hd.erase n) low (by rw [List.length_erase_of_mem hn]; omega)
    rw [List.range_succ]
    exact (List.perm_cons_erase hn).trans ((ih.cons n).trans (List.perm_append_singleton n _).symm)

theorem perm_of_index {α} (as bs : List α) (p : List Nat) (hp : p.length = as.length) (hl : as.length = bs.length)
    (hd : p.Nodup) (hb : ∀ x ∈ p, x < bs.length) (h : ∀ i (hi : i < p.length), as[i]? = bs[p[i]]?) : as.Perm bs := by
  have all : as.map some = p.map (bs[·]?) := by
    apply List.ext_getElem (by simp [hp])
    intro i h1 h2
    simp only [List.length_map] at h1 h2
    have := h i h2
    simp [List.getElem?_eq_getElem h1] at this ⊢
    exact this
  have back : (List.range bs.length).map (bs[·]?) = bs.map some := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp at h1 h2 ⊢
  have := (perm_range bs.length p hd hb (hp.trans hl)).map (bs[·]?)
  rw [← all, back] at this
  simpa using this.filterMap id
#print axioms perm_of_index
