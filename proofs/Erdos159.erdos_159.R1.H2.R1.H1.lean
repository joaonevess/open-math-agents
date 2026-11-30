import OMAReductions.R_Erdos159_erdos_159_R1_H2_R1

open SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H2_R1.H1 := by
  rintro ⟨k, A, hk, hA, h⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), (A : ℝ), by positivity, ?_, by exact_mod_cast hA, ?_⟩
  · rw [div_le_one hk0]; exact_mod_cast hk
  intro n m G S hn h4 hc hdeg hF
  have key := h n m G S hn h4 hc hdeg hF
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have keyR : ((S.card : ℕ) : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast key
  rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k ≠ 0)]
  calc ((S.card : ℕ) : ℝ) ^ k ≤ (A : ℝ) ^ k * (n : ℝ) ^ (2 * k - 1) := keyR
    _ = ((A : ℝ) * (n : ℝ) ^ (2 - 1 / (k : ℝ))) ^ k := by
      rw [mul_pow, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast (n : ℝ) (2 * k - 1)]
      congr 2
      rw [Nat.cast_sub (by omega)]
      push_cast
      field_simp
