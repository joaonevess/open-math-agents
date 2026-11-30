import OMAReductions.R_Erdos238_erdos_238_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R1_H2_R1.H1 := by
  intro A hA
  refine ⟨⌈A⌉₊, Nat.ceil_pos.mpr hA, ?_⟩
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1 / (4 * A)) (by positivity)
  filter_upwards [hlo, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by simp; linarith)] at hx
  simp only [id] at hx
  apply le_min
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have h4 : 4 * (A * Real.log x ^ 2) ≤ x := by
      have := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 4 * A by positivity)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      linarith
    have : ⌊A * Real.log x ^ 2⌋₊ * 4 ≤ ⌊4 * (A * Real.log x ^ 2)⌋₊ := by
      apply Nat.le_floor
      push_cast
      have := Nat.floor_le (show 0 ≤ A * Real.log x ^ 2 by positivity)
      linarith
    exact this.trans (Nat.floor_le_floor h4)
  · apply Nat.floor_le_of_le
    set N := Nat.log 2 (⌊x⌋₊ + 1)
    have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) < 2 ^ (N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) (⌊x⌋₊ + 1)
    push_cast at h2
    have hl := Real.log_lt_log (by linarith) (hfl.trans h2)
    rw [Real.log_pow] at hl
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    have hN : Real.log x ≤ (N : ℝ) + 1 := by
      push_cast at hl
      have : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      nlinarith
    have hsq : Real.log x ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlog0 hN 2
    have hc : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    push_cast
    calc A * Real.log x ^ 2 ≤ A * ((N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq hA.le
      _ ≤ (⌈A⌉₊ : ℝ) * ((N : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hc (by positivity)
