import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H2_R1.H1 := by
  intro h d hd
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN₀⟩ := h d hd (m + 1) (by omega)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have key := hN₀ N hN0
  set S : ℤ := ∑ n ∈ Finset.Icc 1 N,
      ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d) with hS
  have hSR : (∑ n ∈ Finset.Icc 1 N,
      (ArithmeticFunction.liouville n * ArithmeticFunction.liouville (n + d) : ℝ)) = (S : ℝ) := by
    rw [hS]; push_cast; rfl
  rw [hSR, Real.dist_eq, sub_zero]
  have key' : ((m + 1 : ℕ) : ℝ) * |(S : ℝ)| ≤ (N : ℝ) := by
    have := key
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast at key'
  have : |(S : ℝ)| ≤ N / ((m : ℝ) + 1) := by
    rw [le_div_iff₀ hm1]; linarith
  calc |(S : ℝ)| ≤ N / ((m : ℝ) + 1) := this
    _ = 1 / ((m : ℝ) + 1) * N := by ring
    _ < ε * N := by gcongr
