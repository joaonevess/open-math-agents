import OMAStatements.S_mo_510131

theorem OMA.solution : type_of% @OMA.S_mo_510131.main := by
  intro f
  refine ⟨by simp [f], ?_, ?_, ?_⟩
  · have : ContDiff ℝ 1 f := by
      simp only [f]
      fun_prop
    exact this.contDiffOn
  · intro t x ht0 ht1
    have hd : HasFDerivAt (fun y : ℝ => f (t, y)) (t • (ContinuousLinearMap.id ℝ ℝ)) x := by
      have h1 : HasFDerivAt (fun y : ℝ => t * (y + 1)) (t • (ContinuousLinearMap.id ℝ ℝ)) x :=
        ((hasFDerivAt_id x).add_const 1).const_mul t
      exact h1
    refine ⟨ContinuousLinearEquiv.equivOfInverse (t • (ContinuousLinearMap.id ℝ ℝ))
      (t⁻¹ • (ContinuousLinearMap.id ℝ ℝ)) ?_ ?_, ?_⟩
    · intro y
      have : t ≠ 0 := ht0.ne'
      simp [this]
    · intro y
      have : t ≠ 0 := ht0.ne'
      simp [this]
    · rw [hd.fderiv]
      rfl
  · rintro ⟨ε, hε, u, hu, hu0, hf⟩
    have hc := hu 0 ⟨le_refl _, hε⟩
    rw [Metric.continuousWithinAt_iff] at hc
    obtain ⟨δ, hδ, hδ'⟩ := hc (1 / 2) (by norm_num)
    set x : ℝ := min δ ε / 2 with hx
    have hxpos : 0 < x := by
      have : 0 < min δ ε := lt_min hδ hε
      simp only [hx]; linarith
    have hxlt : x < min δ ε := by
      have : 0 < min δ ε := lt_min hδ hε
      simp only [hx]; linarith
    have hxε : x < ε := lt_of_lt_of_le hxlt (min_le_right _ _)
    have hxδ : x < δ := lt_of_lt_of_le hxlt (min_le_left _ _)
    have hmem : x ∈ Set.Ico (0 : ℝ) ε := ⟨hxpos.le, hxε⟩
    have h1 := hf x hmem
    have h2 : u x = -1 := by
      simp only [f] at h1
      have : x * (u x + 1) = 0 := h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hxpos.ne'
      · linarith
    have h3 := hδ' hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hxpos]; exact hxδ)
    rw [h2, hu0, Real.dist_eq] at h3
    norm_num at h3
