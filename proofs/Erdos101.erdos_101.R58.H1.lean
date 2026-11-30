import OMAReductions.R_Erdos101_erdos_101_R58

open EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R58.H1 := by
  refine ⟨?_, ?_⟩
  · intro A B₀ C
    dsimp only
    ring
  · intro S B hB L hL
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hB L hL
    refine ⟨?_, ?_⟩
    · intro X Y Z hX hY hZ
      obtain ⟨s, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hX
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hY
      obtain ⟨u, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · intro p₀ p₁ p₂ p₃ r₁ r₂ _ _ h0 h12 h2 e1 e2
      subst e1 e2
      simp only [dist_left_lineMap, dist_lineMap_lineMap, dist_lineMap_right,
        Real.norm_eq_abs, Real.dist_eq]
      have a1 : |r₁| = r₁ := abs_of_nonneg h0
      have a2 : |r₂| = r₂ := abs_of_nonneg (by linarith)
      have a3 : |r₁ - r₂| = r₂ - r₁ := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith)
      have a4 : |1 - r₂| = 1 - r₂ := abs_of_nonneg (by linarith)
      have a5 : |1 - r₁| = 1 - r₁ := abs_of_nonneg (by linarith)
      simp only [a1, a2, a3, a4, a5]
      constructor <;> ring
