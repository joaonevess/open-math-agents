import OMAReductions.R_Erdos75_erdos_75_R2

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R2.H1 := by
  rintro ⟨V, G, h1, h2, h3⟩
  refine ⟨V, G, h1, h2, ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hmε : 1 / (m:ℝ) < ε := by
    rw [div_lt_iff₀ hmR]
    rw [div_lt_iff₀ hε] at hm
    linarith
  filter_upwards [h3 m hm0, Filter.eventually_ge_atTop 1] with n hn hn1 H hH
  obtain ⟨I, hI1, hI2, hI3⟩ := hn H hH
  refine ⟨I, hI1, hI2, ?_⟩
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have step1 : (n:ℝ) ^ (1 - ε) ≤ (n:ℝ) ^ (1 - 1 / (m:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)
  have hexp : (1 - 1 / (m:ℝ)) * (m:ℝ) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ m from hm0), Nat.cast_one, sub_mul, one_mul, one_div,
      inv_mul_cancel₀ hmR.ne']
  have step2 : ((n:ℝ) ^ (1 - 1 / (m:ℝ))) ^ m = (n:ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast ((n:ℝ) ^ (1 - 1 / (m:ℝ))) m, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (n:ℝ) (m - 1), hexp]
  have step3 : ((n:ℝ) ^ (1 - 1 / (m:ℝ))) ^ m < (I.card:ℝ) ^ m := by
    rw [step2]
    exact_mod_cast hI3
  have step4 : (n:ℝ) ^ (1 - 1 / (m:ℝ)) < I.card :=
    lt_of_pow_lt_pow_left₀ m (by positivity) step3
  show (n:ℝ) ^ (1 - ε) < I.card
  linarith
