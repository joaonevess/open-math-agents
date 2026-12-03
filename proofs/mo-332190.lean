import OMAStatements.S_mo_332190

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332190.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / C 5)
  have hC5 := hC 5
  have hN1 : 1 < (N : ℝ) * C 5 := (div_lt_iff₀ hC5).mp hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    norm_num at hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hirr5 : Irrational (Real.sqrt 5) := by
    have := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
    simpa using this
  have hr0 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs : 0 < 2 * (N : ℝ) + 1 + Real.sqrt 5 := by positivity
  have hα_irr : Irrational (2 / (2 * (N : ℝ) + 1 + Real.sqrt 5)) := by
    rintro ⟨r, hr⟩
    apply hirr5
    refine ⟨2 / r - (2 * N + 1), ?_⟩
    push_cast
    rw [hr]
    field_simp
    ring
  have ha : ((N : ℤ) ^ 2 + N - 1) ≠ 0 := by
    have : (1 : ℤ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN0
    nlinarith
  have key := h (2 / (2 * (N : ℝ) + 1 + Real.sqrt 5)) ((N : ℤ) ^ 2 + N - 1) (-(2 * N + 1)) 1 ha
    (by simp) hα_irr
    (by
      push_cast
      field_simp
      linear_combination hs5) 0 1 one_pos (by norm_num)
  have e5 : (-(2 * (N : ℤ) + 1)) ^ 2 - 4 * ((N : ℤ) ^ 2 + N - 1) * 1 = 5 := by ring
  rw [e5] at key
  simp only [Int.cast_one, Int.cast_zero, sub_zero, one_pow, div_one] at key
  rw [abs_of_pos (by positivity)] at key
  have h2 : 2 / (2 * (N : ℝ) + 1 + Real.sqrt 5) < 1 / N := by
    rw [div_lt_div_iff₀ hs hNpos]
    nlinarith
  have h3 : 1 / (N : ℝ) < C 5 := by
    rw [div_lt_iff₀ hNpos]
    linarith
  linarith
