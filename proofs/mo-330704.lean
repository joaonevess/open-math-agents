import OMAStatements.S_mo_330704

open OMA.S_mo_330704

namespace ZB

theorem deficit_advance (n c : ℕ) (s : BinState n c) (i : Fin n) (hi : (s i).val < c) :
    deficit n c (advance n c s i) + 1 = deficit n c s := by
  unfold deficit
  have key : ∀ j : Fin n, (c - ((advance n c s i) j).val) + (if j = i then 1 else 0) = c - (s j).val := by
    intro j
    have hj := (s j).isLt
    by_cases h : j = i
    · subst h; simp [advance]; omega
    · simp [advance, h]; omega
  calc (∑ j, (c - ((advance n c s i) j).val)) + 1
      = ∑ j, ((c - ((advance n c s i) j).val) + (if j = i then 1 else 0)) := by
        rw [Finset.sum_add_distrib]; simp
    _ = ∑ j, (c - (s j).val) := Finset.sum_congr rfl (fun j _ => key j)

theorem above_full (n c t : ℕ) (ht : t ≤ c) (s : BinState n c) (h : ∀ i, (s i).val = c) :
    above n c t s = n := by
  unfold above
  rw [Finset.filter_true_of_mem (fun i _ => by rw [h i]; exact ht)]
  simp

theorem expected_eq (n c t : ℕ) (ht : t ≤ c) :
    ∀ (k : ℕ) (s : BinState n c), deficit n c s ≤ k → expected n c t k s = n := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hfull : ∀ i, (s i).val = c := by
      intro i
      have h0 : deficit n c s = 0 := by omega
      unfold deficit at h0
      have : c - (s i).val = 0 := (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
      have := (s i).isLt
      omega
    simp only [expected]
    rw [above_full n c t ht s hfull]
  | succ k ih =>
    intro s hs
    simp only [expected]
    by_cases h : (available n c s).Nonempty
    · rw [dif_pos h]
      have hterm : ∀ i ∈ available n c s, expected n c t k (advance n c s i) = n := by
        intro i hi
        apply ih
        have hi' : (s i).val < c := by simpa [available] using hi
        have := deficit_advance n c s i hi'
        omega
      rw [Finset.sum_congr rfl hterm]
      have hcard : ((available n c s).card : ℚ) ≠ 0 := by
        exact_mod_cast (Finset.card_pos.2 h).ne'
      simp only [Finset.sum_const, nsmul_eq_mul]
      field_simp
    · rw [dif_neg h]
      have hfull : ∀ i, (s i).val = c := by
        intro i
        by_contra hne
        apply h
        refine ⟨i, ?_⟩
        simp only [available, Finset.mem_filter, Finset.mem_univ, true_and]
        have := (s i).isLt
        omega
      rw [above_full n c t ht s hfull]

theorem exists_min (n c t m q : ℕ) (ht : t ≤ c) (hq : q ≤ n) :
    ∃ k : ℕ, k ≤ n * c ∧ (q : ℚ) ≤ expected n c t k (initialState n c) ∧
      (∀ j : ℕ, j < k → ¬ ((q : ℚ) ≤ expected n c t j (initialState n c))) ∧
      (k ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c t j (initialState n c)) := by
  classical
  have hP : (q : ℚ) ≤ expected n c t (n * c) (initialState n c) := by
    rw [expected_eq n c t ht (n * c) (initialState n c) (by simp [deficit, initialState])]
    exact_mod_cast hq
  have hex : ∃ k, (q : ℚ) ≤ expected n c t k (initialState n c) := ⟨n * c, hP⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hP, Nat.find_spec hex,
    fun j hj => Nat.find_min hex hj, ⟨fun h => ⟨_, h, Nat.find_spec hex⟩, ?_⟩⟩
  rintro ⟨j, hj, hjP⟩
  exact (Nat.find_min' hex hjP).trans hj

end ZB

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  intro m n c q hnm hq hqn hc
  obtain ⟨k1, h1⟩ := ZB.exists_min n c (c/2) m q (Nat.div_le_self c 2) hqn
  obtain ⟨k2, h2⟩ := ZB.exists_min n c c m q le_rfl hqn
  exact ⟨k1, k2, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩
