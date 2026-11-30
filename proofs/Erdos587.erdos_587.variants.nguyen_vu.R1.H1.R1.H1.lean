import OMAReductions.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos587_erdos_587_variants_nguyen_vu_R1_H1_R1.H1 := by
  rintro ⟨D, C, hD, hC, h⟩
  refine ⟨D, hD, (C : ℝ), by exact_mod_cast hC, ?_⟩
  filter_upwards [h, Filter.eventually_ge_atTop 1] with N hN hN1
  intro p hp B hB h1 h2 h3
  have key := hN p hp B hB h1 h2 h3
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hL : ((Nat.log 3 N : ℕ) : ℝ) ≤ Real.log N := by
    have hpow : 3 ^ Nat.log 3 N ≤ N := Nat.pow_log_le_self 3 (by omega)
    have hpowR : (3 : ℝ) ^ Nat.log 3 N ≤ (N : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at this
    nlinarith [(Nat.cast_nonneg (Nat.log 3 N) : (0 : ℝ) ≤ Nat.log 3 N)]
  have hL0 : (0 : ℝ) ≤ ((Nat.log 3 N : ℕ) : ℝ) := Nat.cast_nonneg _
  have keyR : ((B.card : ℕ) : ℝ) ^ 3 ≤ (C : ℝ) ^ 3 * N * ((Nat.log 3 N : ℕ) : ℝ) ^ (3 * D) := by
    exact_mod_cast key
  rw [Real.nthRoot_of_nonneg hNpos.le]
  have hroot : ((N : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ)) ^ 3 = N :=
    Real.rpow_inv_natCast_pow hNpos.le (by norm_num)
  have hr0 : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) := by positivity
  have hlogN0 : (0 : ℝ) ≤ Real.log N := le_trans hL0 hL
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (3 : ℕ) ≠ 0)]
  calc ((B.card : ℕ) : ℝ) ^ 3 ≤ (C : ℝ) ^ 3 * N * ((Nat.log 3 N : ℕ) : ℝ) ^ (3 * D) := keyR
    _ ≤ (C : ℝ) ^ 3 * N * (Real.log N) ^ (3 * D) := by gcongr
    _ = ((C : ℝ) * (N : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) * Real.log N ^ D) ^ 3 := by
      rw [mul_pow, mul_pow, hroot, ← pow_mul, mul_comm D 3]
