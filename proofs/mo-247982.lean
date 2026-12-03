import OMAStatements.S_mo_247982

theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp k₀
  by_cases h2 : p = 2
  · subst h2
    have hk : k₀ = 3 := by simp [k₀]
    rw [hk]
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    rintro k ⟨hk0, d, hd1, hd2, hd3⟩
    by_contra hlt
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · have : d < 3 := by simpa using hd2
      interval_cases d
      all_goals omega
    · have : d < 5 := by simpa using hd2
      interval_cases d
      all_goals omega
  · have hk : k₀ = 1 := by simp [k₀, h2]
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hodd : Odd p := hp.odd_of_ne_two h2
    have hdvd : 2 ∣ p ^ 1 + 1 := by
      rw [pow_one]
      obtain ⟨m, hm⟩ := hodd
      exact ⟨m + 1, by omega⟩
    rw [hk]
    refine ⟨⟨⟨by norm_num, 2, by norm_num, by rw [pow_one]; omega, hdvd⟩, ?_⟩, 2, by norm_num, by norm_num, by rw [pow_one]; omega, hdvd⟩
    rintro k ⟨hk0, -⟩
    exact hk0
