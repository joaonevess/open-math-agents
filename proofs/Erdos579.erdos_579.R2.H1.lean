import OMAReductions.R_Erdos579_erdos_579_R2

open scoped Classical

theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  unfold OMA.R_Erdos579_erdos_579_R2.H1
  intro h δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  obtain ⟨k, hk, hev⟩ := h (m + 1) (Nat.succ_pos m)
  refine ⟨1 / k, by positivity, ?_⟩
  filter_upwards [hev] with n hn G hG hE
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδm : 1 < δ * ((m : ℝ) + 1) := by
    rw [div_lt_iff₀ hδ] at hm
    nlinarith
  have h2 : n ^ 2 ≤ (m + 1) * G.edgeFinset.card := by
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    have : ((n : ℝ)) ^ 2 ≤ ((m : ℝ) + 1) * G.edgeFinset.card := by
      nlinarith [mul_nonneg hm0 (sub_nonneg.2 hE), mul_nonneg (sub_nonneg.2 hδm.le) hn2]
    exact_mod_cast this
  have h4 : (n : ℝ) ≤ k * G.indepNum := by exact_mod_cast hn G hG h2
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hk']
  linarith
