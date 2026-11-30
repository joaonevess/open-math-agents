import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1.H2 := by
  intro b C hb hC
  have h1 : (fun x : ℝ => x ^ (2 / b)) =o[atTop] Real.exp := isLittleO_rpow_exp_atTop (2 / b)
  have h2 := h1.def (by positivity : (0 : ℝ) < 1 / (2 * C))
  have ht : Tendsto (fun j : ℕ => (j : ℝ) ^ b) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h2] with j hj
  have hpow : ((j : ℝ) ^ b) ^ (2 / b) = (j : ℝ) ^ 2 := by
    rw [← Real.rpow_mul (Nat.cast_nonneg j)]
    have : b * (2 / b) = 2 := by field_simp
    rw [this, Real.rpow_two]
  simp only [hpow, Real.norm_eq_abs] at hj
  rw [abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)] at hj
  have hE := Real.exp_pos ((j : ℝ) ^ b)
  calc C * (j : ℝ) ^ 2 ≤ C * (1 / (2 * C) * Real.exp ((j : ℝ) ^ b)) := by gcongr
    _ = Real.exp ((j : ℝ) ^ b) / 2 := by field_simp
    _ < _ := by linarith
