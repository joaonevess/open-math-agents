import OMAReductions.R_Bugeaud01_waldschmidt_R1_H1_R1

open Filter

theorem OMA.solution : OMA.R_Bugeaud01_waldschmidt_R1_H1_R1.H1 := by
  rintro ⟨k, N, hk, h⟩
  refine ⟨k, by exact_mod_cast hk, ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hN : N ≤ n := le_trans (le_max_left _ _) hn
  have h1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ k := by
    have : (0 : ℝ) < n := by exact_mod_cast h1
    positivity
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_eq_one_div, div_lt_iff₀ hpos]
  have := h n hN
  linarith [mul_comm ((n : ℝ) ^ k) (distToNearestInt (Real.exp n))]
