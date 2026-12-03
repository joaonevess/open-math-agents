import OMAStatements.S_mo_450807

theorem OMA.solution : type_of% @OMA.S_mo_450807.main := by
  have ratsmul : ∀ q : ℚ, (q : ℝ) = q • (1 : ℝ) := by
    intro q; rw [Rat.smul_def]; simp
  refine ⟨?_, ?_⟩
  · intro f hf x
    have hq : ∀ q : ℚ, f (q : ℝ) = (q : ℝ) * f 1 := by
      intro q
      have e : f ((q : ℝ)) = f (q • (1 : ℝ)) := by rw [← ratsmul q]
      rw [e, map_smul, Rat.smul_def]
    have hc : 0 ≤ f 1 := by
      have := hf (zero_le_one : (0 : ℝ) ≤ 1)
      simpa using this
    apply le_antisymm
    · by_contra hlt
      push_neg at hlt
      rcases hc.eq_or_lt with h0 | hpos
      · obtain ⟨r, hr⟩ := exists_rat_gt x
        have h3 := hf hr.le
        rw [hq r, ← h0] at h3
        rw [← h0] at hlt
        simp at h3 hlt
        linarith
      · have h4 : x < f x / f 1 := by rw [lt_div_iff₀ hpos]; exact hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h4
        have h3 := hf hr1.le
        rw [hq r] at h3
        have h5 : (r : ℝ) * f 1 < f x := by rw [lt_div_iff₀ hpos] at hr2; exact hr2
        linarith
    · by_contra hlt
      push_neg at hlt
      rcases hc.eq_or_lt with h0 | hpos
      · obtain ⟨r, hr⟩ := exists_rat_lt x
        have h3 := hf hr.le
        rw [hq r, ← h0] at h3
        rw [← h0] at hlt
        simp at h3 hlt
        linarith
      · have h4 : f x / f 1 < x := by rw [div_lt_iff₀ hpos]; exact hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h4
        have h3 := hf hr2.le
        rw [hq r] at h3
        have h5 : f x < (r : ℝ) * f 1 := by rw [div_lt_iff₀ hpos] at hr1; exact hr1
        linarith
  · have hnot : Real.sqrt 2 ∉ Submodule.span ℚ {(1 : ℝ)} := by
      intro h
      rw [Submodule.mem_span_singleton] at h
      obtain ⟨q, hq⟩ := h
      exact irrational_sqrt_two ⟨q, by rw [ratsmul q]; exact hq⟩
    obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have h1 : φ 1 = 0 := by
      have hm : φ 1 ∈ (Submodule.span ℚ {(1 : ℝ)}).map φ :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
      rw [hmap] at hm
      simpa using hm
    have hφq : ∀ q : ℚ, φ (q : ℝ) = 0 := by
      intro q
      have e : φ ((q : ℝ)) = φ (q • (1 : ℝ)) := by rw [← ratsmul q]
      rw [e, map_smul, h1, smul_zero]
    refine ⟨LinearMap.id, LinearMap.id + (Algebra.linearMap ℚ ℝ) ∘ₗ φ, ?_, ?_⟩
    · intro q
      simp [hφq q]
    · intro h
      simp at h
      exact hφ h
