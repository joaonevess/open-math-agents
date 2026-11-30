import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H1 := by
  intro hnz u₀ hu₀
  by_cases hex : ∃ x : ℝ³, u₀ x ≠ 0
  · rcases hnz u₀ hu₀ hex with h | ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hvs, hps, hbd⟩, hblow⟩
    · exact Or.inl h
    · right
      refine ⟨T, hT, v, p, ⟨hns, hdiv, hinit, hvs, hps, ?_⟩, ?_⟩
      · intro m T' hT'
        obtain ⟨k, hk⟩ := exists_nat_gt (T / (T - T'))
        obtain ⟨C, hC⟩ := hbd m k
        refine ⟨C, fun t ht => ?_⟩
        rw [ENNReal.ofReal_natCast]
        apply hC t
        refine ⟨ht.1, le_trans ht.2 ?_⟩
        have hTT : 0 < T - T' := by linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [le_div_iff₀ hk2]
        rw [div_lt_iff₀ hTT] at hk
        nlinarith
      · intro M
        obtain ⟨k, hk⟩ := exists_nat_ge M
        obtain ⟨x, t, ht, hlt⟩ := hblow k
        exact ⟨x, t, ht, lt_of_le_of_lt hk hlt⟩
  · push Not at hex
    left
    refine ⟨fun _ _ => 0, fun _ _ => 0, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x t _
      simp
    · intro x t _
      simpa using divergence_zero (n := 3) x
    · intro x
      simp [hex x]
    · exact contDiffOn_const
    · exact contDiffOn_const
    · intro t _
      simpa using (MemLp.zero : MemLp (0 : ℝ³ → ℝ) 2 volume)
    · exact ⟨1, fun t _ => by simp⟩

