import OMAStatements.S_arxiv_1805_09126

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n h u v i hh
    have hh' : h ≠ 0 := hh.ne'
    simp only [OMA.S_arxiv_1805_09126.perD, OMA.S_arxiv_1805_09126.perA]
    field_simp
    ring
  · intro N h u v i hh hN hi
    have hh' : h ≠ 0 := hh.ne'
    simp only [OMA.S_arxiv_1805_09126.bdD, OMA.S_arxiv_1805_09126.bdA]
    split_ifs <;> field_simp <;> ring
  · intro x j s c hc
    by_contra hcon
    have hcon' : ∀ k ∈ s, k ≠ 0 → 0 ≤ c k := fun k hk hk0 =>
      not_lt.1 (fun hlt => hcon ⟨k, hk, hk0, hlt⟩)
    have h4 := hc 4 (by norm_num)
    have h2 := hc 2 (by norm_num)
    simp only [if_true] at h2
    simp only [show (4 : ℕ) ≠ 2 by norm_num, if_false] at h4
    have hnn : ∀ k ∈ s, 0 ≤ c k * (x (j + k) - x j) ^ 4 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp
      · exact mul_nonneg (hcon' k hk hk0) (by positivity)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h4
    have h2' : ∑ k ∈ s, c k * (x (j + k) - x j) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := hz k hk
      rcases mul_eq_zero.1 this with h | h
      · simp [h]
      · have := pow_eq_zero_iff (by norm_num : (4:ℕ) ≠ 0) |>.1 h
        simp [this]
    rw [h2'] at h2
    norm_num at h2
