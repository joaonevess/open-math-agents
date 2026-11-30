import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P h δ hδ L
  set m := ⌈1 / δ⌉₊ with hm
  have hmpos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : 1 / (m : ℝ) ≤ δ := by
    rw [div_le_iff₀ hmR]
    have := Nat.le_ceil (1 / δ)
    rw [← hm] at this
    have := (div_le_iff₀ hδ).mp this
    linarith [mul_comm δ (m : ℝ)]
  obtain ⟨M, hML, S, hP, hb⟩ := h m hmpos L
  refine ⟨M, hML, S, hP, ?_⟩
  have hb' : (((m : ℝ) - 1) * Real.sqrt M) ^ 2 ≤ ((m : ℝ) * S.card) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    have : (((m - 1) ^ 2 * M : ℕ) : ℝ) ≤ ((m * S.card) ^ 2 : ℕ) := by exact_mod_cast hb
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at this
    linarith
  have hm1' : (0 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    linarith
  have hc := le_of_pow_le_pow_left₀ (two_ne_zero) (by positivity) hb'
  have hs : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have : (1 - δ) * Real.sqrt M ≤ (1 - 1 / (m : ℝ)) * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  refine this.trans ?_
  rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, sub_le_iff_le_add, ← sub_le_iff_le_add',
    le_div_iff₀ hmR]
  nlinarith
