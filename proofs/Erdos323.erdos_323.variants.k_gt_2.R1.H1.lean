import OMAReductions.R_Erdos323_erdos_323_variants_k_gt_2_R1

theorem OMA.solution : OMA.R_Erdos323_erdos_323_variants_k_gt_2_R1.H1 := by
  intro h k hk
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / c)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hmpos : 0 < m := by exact_mod_cast hm0
  obtain ⟨N, hN⟩ := h k hk m hmpos
  rw [Filter.eventually_atTop]
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have h2 : (m : ℝ) * (Erdos323.f k k x : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
  have hcm : 1 ≤ c * m := by
    rw [div_lt_iff₀ hc] at hm
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hf : (0 : ℝ) ≤ (Erdos323.f k k x : ℝ) := by positivity
  nlinarith
