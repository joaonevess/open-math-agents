import OMAReductions.R_Erdos1192_erdos_1192_R1_H2_R1

open Filter Finset Asymptotics

theorem OMA.solution : OMA.R_Erdos1192_erdos_1192_R1_H2_R1.H1 := by
  intro a C J h
  apply IsBigO.of_bound (2 * C)
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_ge_atTop 1] with x hx hx1
  have hJ : J ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hx
  set j := Nat.log 2 x + 1
  have hlt : x < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) x
  have hle : 2 ^ j ≤ 2 * x := by
    have := Nat.pow_log_le_self 2 (show x ≠ 0 by omega)
    rw [pow_succ]; omega
  have hsum : ∑ n ∈ range (x + 1), a n ≤ 2 * C * x := by
    calc ∑ n ∈ range (x + 1), a n ≤ ∑ n ∈ range (2 ^ j + 1), a n :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      _ ≤ C * 2 ^ j := h j (by omega)
      _ ≤ C * (2 * x) := Nat.mul_le_mul_left _ hle
      _ = 2 * C * x := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have : ((∑ n ∈ range (x + 1), a n : ℕ) : ℝ) ≤ ((2 * C * x : ℕ) : ℝ) := by exact_mod_cast hsum
  push_cast at this
  exact this
