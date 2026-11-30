import OMAReductions.R_ABC_abc_R1_H2_R1

theorem OMA.solution : OMA.R_ABC_abc_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : (0 : ℕ) < m := by exact_mod_cast hm0
    omega
  have hmε : 1 < (m : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hm; linarith
  obtain ⟨B, hB⟩ := h m hm1
  refine ⟨B, fun X z Y hz hcop hBr hY hrst => ?_⟩
  have key := hB X z Y hz hcop hBr hY hrst
  have hR1' : 1 ≤ ABC.radical z := by omega
  have hR1 : (1 : ℝ) ≤ (ABC.radical z : ℝ) := by exact_mod_cast hR1'
  have hR0 : (0 : ℝ) ≤ (ABC.radical z : ℝ) := by linarith
  have keyR : ((2 * X : ℕ) : ℝ) ^ m ≤ (ABC.radical z : ℝ) ^ (2 * m + 2) := by exact_mod_cast key
  rw [← Real.rpow_natCast (ABC.radical z : ℝ) (2 * m + 2)] at keyR
  have hE : ((ABC.radical z : ℝ) ^ (1 + ε)) ^ 2 = (ABC.radical z : ℝ) ^ (2 + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0]
    congr 1
    push_cast
    ring
  rw [hE, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : m ≠ 0)]
  calc (2 * (X : ℝ)) ^ m = ((2 * X : ℕ) : ℝ) ^ m := by push_cast; rfl
    _ ≤ (ABC.radical z : ℝ) ^ (((2 * m + 2 : ℕ) : ℝ)) := keyR
    _ ≤ (ABC.radical z : ℝ) ^ ((2 + 2 * ε) * m) := by
      apply Real.rpow_le_rpow_of_exponent_le hR1
      push_cast
      nlinarith
    _ = ((ABC.radical z : ℝ) ^ (2 + 2 * ε)) ^ m := Real.rpow_mul_natCast hR0 _ _
