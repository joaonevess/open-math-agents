import OMAReductions.R_oeis_a005432_R2
import Mathlib

open Filter

namespace A7BRoeis_a005432_R2_H1


end A7BRoeis_a005432_R2_H1

open A7BRoeis_a005432_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a005432_R2.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h j
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨hlo, hhi⟩ := hN n (le_of_max_le_left hn)
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hA0 : 0 < OMA.S_oeis_a005432.a n := by
    rcases Nat.eq_zero_or_pos (OMA.S_oeis_a005432.a n) with h0 | h0
    · rw [h0, zero_pow (by positivity)] at hlo
      exact absurd hlo (Nat.not_le.mpr (by positivity))
    · exact h0
  have hlo' : ((2 : ℝ)) ^ (n ^ 2 * j) ≤ (OMA.S_oeis_a005432.a n : ℝ) ^ (16 * (j + 1)) := by
    exact_mod_cast hlo
  have hhi' : (OMA.S_oeis_a005432.a n : ℝ) ^ (16 * (j + 1)) ≤ (2 : ℝ) ^ (n ^ 2 * (j + 2)) := by
    exact_mod_cast hhi
  have hAr : (0 : ℝ) < OMA.S_oeis_a005432.a n := by exact_mod_cast hA0
  have l1 := Real.log_le_log (by positivity) hlo'
  have l2 := Real.log_le_log (by positivity) hhi'
  rw [Real.log_pow, Real.log_pow] at l1 l2
  push_cast at l1 l2
  have hnr : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn1
    positivity
  have hyA : Real.log (OMA.S_oeis_a005432.a n) =
      (Real.log (OMA.S_oeis_a005432.a n) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
    field_simp
  generalize Real.log (OMA.S_oeis_a005432.a n) / (n : ℝ) ^ 2 = y at hyA ⊢
  rw [hyA] at l1 l2
  have m1 : ((j : ℝ) * Real.log 2) * (n : ℝ) ^ 2 ≤ (16 * ((j : ℝ) + 1) * y) * (n : ℝ) ^ 2 := by
    linarith
  have m2 : (16 * ((j : ℝ) + 1) * y) * (n : ℝ) ^ 2 ≤ (((j : ℝ) + 2) * Real.log 2) * (n : ℝ) ^ 2 := by
    linarith
  have k1 := le_of_mul_le_mul_right m1 hnr
  have k2 := le_of_mul_le_mul_right m2 hnr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hb : |(y - Real.log 2 / 16) * ((j : ℝ) + 1)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hj1] at hb
  rw [Real.dist_eq]
  calc |y - Real.log 2 / 16| < 1 / ((j : ℝ) + 1) := by
        rw [lt_div_iff₀ hj1]; linarith
    _ < ε := hj
