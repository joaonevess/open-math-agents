import OMAStatements.S_mo_101412

theorem OMA.solution : type_of% @OMA.S_mo_101412.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact isOpen_Ioo.locallyCompactSpace
  · infer_instance
  · rintro ⟨n, Y, hY, ⟨e⟩⟩
    have : CompleteSpace Y := hY.completeSpace_coe
    have h1 : CompleteSpace (Set.Ioo (0:ℝ) 1) := (completeSpace_congr e.isUniformEmbedding).mpr this
    have h2 : IsComplete (Set.Ioo (0:ℝ) 1) := completeSpace_coe_iff_isComplete.mp h1
    have h3 := h2.isClosed
    have h4 := closure_Ioo (show (0:ℝ) ≠ 1 by norm_num)
    rw [h3.closure_eq] at h4
    have h5 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_refl _, zero_le_one⟩
    rw [← h4] at h5
    exact lt_irrefl _ h5.1
