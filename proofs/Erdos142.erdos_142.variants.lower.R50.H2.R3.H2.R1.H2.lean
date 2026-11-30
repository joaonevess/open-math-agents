import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1

open Filter Asymptotics Real

namespace A9E142Poly

lemma key (C b : ℕ) : ∀ᶠ y : ℝ in atTop,
    (C : ℝ) * (2 + log (y ^ b + 1)) ^ C ≤ y := by
  set K : ℝ := (C : ℝ) * ((3 : ℝ) + b) ^ C with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : (fun y : ℝ => log y ^ C) =o[atTop] id := isLittleO_pow_log_id_atTop
  have h2 := h1.def (by positivity : (0 : ℝ) < 1 / (K + 1))
  filter_upwards [h2, eventually_ge_atTop (exp 1)] with y hy hye
  have hy1 : 1 ≤ y := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hye
  have hy0 : 0 < y := by linarith
  have hlog1 : 1 ≤ log y := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hye
  have hyb : 1 ≤ y ^ b := one_le_pow₀ hy1
  have hl : log (y ^ b + 1) ≤ log 2 + b * log y := by
    calc log (y ^ b + 1) ≤ log (2 * y ^ b) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = log 2 + b * log y := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hl2 : log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hnn : 0 ≤ 2 + log (y ^ b + 1) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ y ^ b + 1); linarith
  have hbase : 2 + log (y ^ b + 1) ≤ ((3 : ℝ) + b) * log y := by
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    nlinarith
  simp only [Real.norm_eq_abs, id] at hy
  rw [abs_of_nonneg (by positivity), abs_of_pos hy0] at hy
  calc (C : ℝ) * (2 + log (y ^ b + 1)) ^ C ≤ (C : ℝ) * (((3 : ℝ) + b) * log y) ^ C := by
        gcongr
    _ = K * log y ^ C := by rw [mul_pow, hK]; ring
    _ ≤ K * (1 / (K + 1) * y) := by gcongr
    _ ≤ y := by
        rw [← mul_assoc]
        have : K * (1 / (K + 1)) ≤ 1 := by
          rw [mul_one_div, div_le_one (by linarith)]; linarith
        nlinarith

end A9E142Poly

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R3_H2_R1.H2 := by
  intro C b
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (A9E142Poly.key C b), eventually_ge_atTop 1] with N hN hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  calc exp ((C : ℝ) * (2 + log (log (N : ℝ) ^ b + 1)) ^ C) ≤ exp (log (N : ℝ)) :=
        Real.exp_le_exp.mpr hN
    _ = N := Real.exp_log hNpos
