import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R2.H1 := by
  intro h m hm
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkR : (0:ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hkR
  have hkε : 1 / (k:ℝ) < ε := by
    rw [div_lt_iff₀ hkR]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨N, hN⟩ := h m hm k hk0
  refine ⟨max N 2, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n (le_of_max_le_left hn)
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  set H := Erdos626.h m n with hHdef
  have hH : 0 < H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · exfalso
      rw [h0, zero_pow (by positivity), zero_mul] at h1
      have : 0 < n ^ (2 * k) := by positivity
      omega
    · exact h0
  have hHR : (0:ℝ) < H := by exact_mod_cast hH
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hm1 : (0:ℝ) < (m:ℝ) + 1 := by positivity
  have L1 : (2 * (k:ℝ)) * Real.log n ≤
      ((k:ℝ) * ((m:ℝ) + 1)) * Real.log H + ((m:ℝ) + 1) * Real.log n := by
    have c1 : ((n:ℝ)) ^ (2 * k) ≤ ((H:ℝ)) ^ (k * (m + 1)) * ((n:ℝ)) ^ (m + 1) := by
      exact_mod_cast h1
    have := Real.log_le_log (by positivity) c1
    rw [Real.log_mul (pow_pos hHR _).ne' (pow_pos hnR _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  have L2 : ((k:ℝ) * ((m:ℝ) + 1)) * Real.log H ≤ (2 * (k:ℝ) + ((m:ℝ) + 1)) * Real.log n := by
    have c2 : ((H:ℝ)) ^ (k * (m + 1)) ≤ ((n:ℝ)) ^ (2 * k + (m + 1)) := by
      exact_mod_cast h2
    have := Real.log_le_log (pow_pos hHR _) c2
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  set L := Real.log n
  set a := Real.log (H:ℝ)
  set q := a / L with hq
  have ha : a = q * L := by rw [hq, div_mul_cancel₀ _ hL.ne']
  rw [ha] at L1 L2
  have e1 : 2 * (k:ℝ) ≤ (k:ℝ) * ((m:ℝ) + 1) * q + ((m:ℝ) + 1) :=
    le_of_mul_le_mul_right (by linarith) hL
  have e2 : (k:ℝ) * ((m:ℝ) + 1) * q ≤ 2 * (k:ℝ) + ((m:ℝ) + 1) :=
    le_of_mul_le_mul_right (by linarith) hL
  have f1 : q - 2 / ((m:ℝ) + 1) + 1 / (k:ℝ) =
      ((k:ℝ) * ((m:ℝ) + 1) * q - 2 * k + ((m:ℝ) + 1)) / ((k:ℝ) * ((m:ℝ) + 1)) := by
    field_simp
  have f2 : q - 2 / ((m:ℝ) + 1) - 1 / (k:ℝ) =
      ((k:ℝ) * ((m:ℝ) + 1) * q - 2 * k - ((m:ℝ) + 1)) / ((k:ℝ) * ((m:ℝ) + 1)) := by
    field_simp
  have g1 : 0 ≤ ((k:ℝ) * ((m:ℝ) + 1) * q - 2 * k + ((m:ℝ) + 1)) / ((k:ℝ) * ((m:ℝ) + 1)) :=
    div_nonneg (by linarith) (by positivity)
  have g2 : ((k:ℝ) * ((m:ℝ) + 1) * q - 2 * k - ((m:ℝ) + 1)) / ((k:ℝ) * ((m:ℝ) + 1)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
