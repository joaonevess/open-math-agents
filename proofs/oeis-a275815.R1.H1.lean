import OMAReductions.R_oeis_a275815_R1


namespace A7A275815

open OMA.S_oeis_a275815

/-- Boundary predicate on coordinates. -/
abbrev OnB (n x y : ℕ) : Prop := x = 0 ∨ x + 1 = n ∨ y = 0 ∨ y + 1 = n

/-- From an interior point, every ray reaches the boundary within fewer than `n` steps. -/
theorem ray_hits (n a b : ℕ) (ha : 1 ≤ a) (ha' : a + 2 ≤ n) (hb : 1 ≤ b) (hb' : b + 2 ≤ n)
    (v : ℤ × ℤ) (hv : v ∈ rays) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ ∃ x y : ℕ, x < n ∧ y < n ∧ OnB n x y ∧
      (x : ℤ) = a + k * v.1 ∧ (y : ℤ) = b + k * v.2 := by
  simp only [rays, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases le_total a b with h | h
    · exact ⟨a, by omega, by omega, 0, b - a, by omega, by omega, Or.inl rfl, by push_cast; ring,
        by push_cast [Nat.cast_sub h]; ring⟩
    · exact ⟨b, by omega, by omega, a - b, 0, by omega, by omega, Or.inr (Or.inr (Or.inl rfl)),
        by push_cast [Nat.cast_sub h]; ring, by push_cast; ring⟩
  · exact ⟨a, by omega, by omega, 0, b, by omega, by omega, Or.inl rfl, by push_cast; ring,
      by push_cast; ring⟩
  · rcases le_total a (n - 1 - b) with h | h
    · exact ⟨a, by omega, by omega, 0, b + a, by omega, by omega, Or.inl rfl, by push_cast; ring,
        by push_cast; ring⟩
    · refine ⟨n - 1 - b, by omega, by omega, a - (n - 1 - b), n - 1, by omega, by omega,
        Or.inr (Or.inr (Or.inr (by omega))), ?_, ?_⟩ <;> omega
  · exact ⟨b, by omega, by omega, a, 0, by omega, by omega, Or.inr (Or.inr (Or.inl rfl)),
      by push_cast; ring, by push_cast; ring⟩
  · refine ⟨n - 1 - b, by omega, by omega, a, n - 1, by omega, by omega,
      Or.inr (Or.inr (Or.inr (by omega))), by push_cast; ring, ?_⟩
    omega
  · rcases le_total (n - 1 - a) b with h | h
    · refine ⟨n - 1 - a, by omega, by omega, n - 1, b - (n - 1 - a), by omega, by omega,
        Or.inr (Or.inl (by omega)), ?_, ?_⟩ <;> omega
    · exact ⟨b, by omega, by omega, a + b, 0, by omega, by omega, Or.inr (Or.inr (Or.inl rfl)),
        by push_cast; ring, by push_cast; ring⟩
  · refine ⟨n - 1 - a, by omega, by omega, n - 1, b, by omega, by omega,
      Or.inr (Or.inl (by omega)), ?_, by push_cast; ring⟩
    omega
  · rcases le_total a b with h | h
    · refine ⟨n - 1 - b, by omega, by omega, a + (n - 1 - b), n - 1, by omega, by omega,
        Or.inr (Or.inr (Or.inr (by omega))), ?_, ?_⟩ <;> omega
    · refine ⟨n - 1 - a, by omega, by omega, n - 1, b + (n - 1 - a), by omega, by omega,
        Or.inr (Or.inl (by omega)), ?_, ?_⟩ <;> omega

/-- The queens on the boundary of the board. -/
def border (n : ℕ) : Finset (Square n) :=
  Finset.univ.filter (fun q => OnB n q.1.val q.2.val)

theorem card_filter_rays (n : ℕ) (p : Square n) [DecidablePred (canArrive (border n) p)] :
    (rays.filter (canArrive (border n) p)).card =
      if OnB n p.1.val p.2.val then 0 else 8 := by
  split_ifs with hp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hc
    exact hc.1 (by simp [border, hp])
  · have hall : rays.filter (canArrive (border n) p) = rays := by
      rw [Finset.filter_eq_self]
      intro v hv
      have h1 := p.1.isLt
      have h2 := p.2.isLt
      simp only [OnB, not_or] at hp
      obtain ⟨k, hk1, hkn, x, y, hx, hy, hB, hxe, hye⟩ :=
        ray_hits n p.1.val p.2.val (by omega) (by omega) (by omega) (by omega) v hv
      refine ⟨by simp [border, OnB, hp], (⟨x, hx⟩, ⟨y, hy⟩), by simp [border, hB], k,
        Finset.mem_Ico.mpr ⟨hk1, hkn⟩, hxe, hye⟩
    rw [hall]; rfl

theorem card_inner (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val + 2 ≤ n)).card = n - 2 := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if 1 ≤ i ∧ i + 2 ≤ n then 1 else 0),
    ← Finset.card_filter]
  have : (Finset.range n).filter (fun i => 1 ≤ i ∧ i + 2 ≤ n) = Finset.Ico 1 (n - 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Nat.card_Ico]; omega

theorem sol : ∀ n : ℕ, 6 ≤ n → (8*(n-2)^2) ∈ {m : ℕ | ∃ s : Finset (Square n), moves s = m} := by
  intro n hn
  refine ⟨border n, ?_⟩
  classical
  unfold moves
  simp_rw [card_filter_rays]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hI : Finset.univ.filter (fun p : Square n => ¬ OnB n p.1.val p.2.val) =
      (Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val + 2 ≤ n)) ×ˢ
        (Finset.univ.filter (fun i : Fin n => 1 ≤ i.val ∧ i.val + 2 ≤ n)) := by
    ext ⟨a, b⟩
    have := a.isLt
    have := b.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, OnB]
    omega
  rw [hI, Finset.card_product, card_inner n (by omega)]
  ring

end A7A275815

theorem OMA.solution : OMA.R_oeis_a275815_R1.H1 := A7A275815.sol
