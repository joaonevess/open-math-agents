import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1.H1 := by
  intro F G hG hF α hα m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp (hG α hα) (1 / (2 * m)) (by positivity)
  have hmin : 0 < min δ (α - 1) := lt_min hδ (by linarith)
  obtain ⟨d0, hd0⟩ := exists_nat_gt (1 / min δ (α - 1))
  have hdpos : (0 : ℝ) < (d0 : ℝ) + 1 := by positivity
  have hd : 1 / ((d0 : ℝ) + 1) < min δ (α - 1) := (one_div_lt hdpos hmin).mpr (by linarith)
  have hd1 : 1 / ((d0 : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hdpos]; linarith [(Nat.cast_nonneg d0 : (0 : ℝ) ≤ d0)]
  obtain ⟨M, hM⟩ := exists_nat_gt (α + 1)
  obtain ⟨K0, hK0⟩ := eventually_atTop.mp (hF M (2 * m) (by omega))
  refine ⟨d0 + 1, max K0 2, by omega, fun k hk n hn => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
  have hkK0 : K0 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hlogk : 0 < Real.log k := Real.log_pos hk1
  push_cast at hn
  set β := Real.log (n : ℝ) / Real.log (k : ℝ) with hβ
  have hβδ : |β - α| < δ := lt_of_lt_of_le hn (le_trans hd.le (min_le_left _ _))
  have hβ1 : |β - α| < α - 1 := lt_of_lt_of_le hn (le_trans hd.le (min_le_right _ _))
  have hlow : 1 < β := by
    have := (abs_lt.mp hβ1).1; linarith
  have hup : β < M := by
    have := (abs_lt.mp hn).2; linarith
  have hn_pos : (0 : ℝ) < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      rw [hβ, h0] at hlow
      simp at hlow
      linarith
    · exact_mod_cast h0
  have hlogn : Real.log k < Real.log n := by
    have := (one_lt_div hlogk).mp hlow; linarith
  have hkn : k < n := by
    have := (Real.log_lt_log_iff (by positivity) hn_pos).mp hlogn
    exact_mod_cast this
  have hnk : n ≤ k ^ M := by
    have h1 : Real.log n < M * Real.log k := (div_lt_iff₀ hlogk).mp hup
    rw [← Real.log_pow] at h1
    have := (Real.log_lt_log_iff hn_pos (by positivity)).mp h1
    have : n < k ^ M := by exact_mod_cast this
    omega
  have key := hK0 k hkK0 n hkn hnk
  have hGβ := hGδ (show dist β α < δ by rw [Real.dist_eq]; exact hβδ)
  rw [Real.dist_eq] at hGβ
  push_cast at key
  calc |F n k - G α| ≤ |F n k - G β| + |G β - G α| := abs_sub_le _ _ _
    _ ≤ 1 / (2 * m) + 1 / (2 * m) := by linarith
    _ = 1 / m := by field_simp; ring
