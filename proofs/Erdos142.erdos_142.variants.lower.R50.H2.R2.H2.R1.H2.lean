import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1.H2 := by
  intro C c e hC hc he m
  have h1 : (fun y : ℝ => y ^ ((m : ℝ) / e)) =o[atTop] fun y => Real.exp (c * y) :=
    isLittleO_rpow_exp_pos_mul_atTop ((m : ℝ) / e) hc
  have h2 := h1.def (by positivity : (0 : ℝ) < 1 / (2 * C))
  have ht : Tendsto (fun x : ℝ => x ^ e) atTop atTop := tendsto_rpow_atTop he
  filter_upwards [ht.eventually h2, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hpow : (x ^ e) ^ ((m : ℝ) / e) = x ^ m := by
    rw [← Real.rpow_mul hx0]
    have : e * ((m : ℝ) / e) = m := by field_simp
    rw [this, Real.rpow_natCast]
  simp only [hpow, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity), abs_of_pos (Real.exp_pos _)] at hx
  have hE : Real.exp (-c * x ^ e) * Real.exp (c * x ^ e) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-c * x ^ e) := Real.exp_pos _
  calc x ^ m * (C * Real.exp (-c * x ^ e))
      ≤ (1 / (2 * C) * Real.exp (c * x ^ e)) * (C * Real.exp (-c * x ^ e)) := by gcongr
    _ = 1 / 2 * (Real.exp (-c * x ^ e) * Real.exp (c * x ^ e)) := by field_simp
    _ = 1 / 2 := by rw [hE, mul_one]
    _ < 1 := by norm_num
