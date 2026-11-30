import OMAReductions.R_Erdos661_erdos_661_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R1.H1 := by
  intro ε hε
  set k := ⌈1 / ε⌉₊ with hk
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk1 : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := Nat.le_ceil (1 / ε)
    rw [← hk] at this
    have := (div_le_iff₀ hε).mp this
    linarith [mul_comm ε (k : ℝ)]
  refine ⟨k, hkpos, fun n d hn h => ?_⟩
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
  -- log n < Nat.log 2 n + 1
  have hlt : Real.log n < (Nat.log 2 n : ℝ) + 1 := by
    have h2 : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have hl := Real.log_lt_log (by linarith) h2
    rw [Real.log_pow] at hl
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      linarith
    have : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
    push_cast at hl
    nlinarith
  have hR : ((k : ℝ) * d) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 := by
    have : (((k * d) ^ 2 * (Nat.log 2 n + 1) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    have hsq : (0 : ℝ) ≤ ((k : ℝ) * d) ^ 2 := sq_nonneg _
    nlinarith
  have hsqrt : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr hlogpos
  have hkd : (k : ℝ) * d * Real.sqrt (Real.log n) ≤ n := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [mul_pow, Real.sq_sqrt hlogpos.le]
    exact hR
  have hd : (d : ℝ) ≤ (1 / (k : ℝ)) * ((n : ℝ) / Real.sqrt (Real.log n)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hkR, le_div_iff₀ hsqrt]
    linarith [hkd]
  refine hd.trans (mul_le_mul_of_nonneg_right hk1 (by positivity))
