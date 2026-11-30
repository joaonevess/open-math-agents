import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1

namespace A5TwentyOne

theorem key (c : ℕ → ℕ) (h : ∀ j : ℕ, ∃ H₀ : ℕ, ∀ H ≥ H₀, c H ^ (j + 1) ≤ H) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ H : ℕ, 1 < H → (c H : ℝ) ≤ (H : ℝ) ^ f H := by
  refine ⟨fun H => Real.log (c H) / Real.log H, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨H₀, hH₀⟩ := h j
    refine ⟨max H₀ 2, fun H hH => ?_⟩
    have h1 := hH₀ H (le_of_max_le_left hH)
    have hH2 : 2 ≤ H := le_of_max_le_right hH
    have hL : 0 < Real.log H := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
    have hc0 : 0 ≤ Real.log (c H) := Real.log_natCast_nonneg _
    have hj0 : (0:ℝ) < (j:ℝ) + 1 := by positivity
    have hc1 : ((j:ℝ) + 1) * Real.log (c H) ≤ Real.log H := by
      rcases Nat.eq_zero_or_pos (c H) with h0 | h0
      · rw [h0]; simp; positivity
      · have c1 : ((c H : ℝ)) ^ (j + 1) ≤ (H:ℝ) := by exact_mod_cast h1
        have := Real.log_le_log (by positivity) c1
        rw [Real.log_pow] at this
        push_cast at this
        linarith
    have hj' : 1 < ε * ((j:ℝ) + 1) := by rwa [div_lt_iff₀ hj0] at hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hc0 hL.le), div_lt_iff₀ hL]
    nlinarith
  · intro H hH
    rcases Nat.eq_zero_or_pos (c H) with h0 | h0
    · simp [h0]
    · have hHR : (1:ℝ) < H := by exact_mod_cast hH
      show (c H : ℝ) ≤ (H:ℝ) ^ (Real.log (c H) / Real.log H)
      rw [Real.log_div_log, Real.rpow_logb (by positivity) hHR.ne' (by exact_mod_cast h0)]

end A5TwentyOne

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_twentyone_le_rank_height_count_asymptotic_R1.H1 := by
  intro h
  exact A5TwentyOne.key _ h
