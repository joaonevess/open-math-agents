import OMAStatements.S_mo_413049

open OMA.S_mo_413049

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro G D f g hG hD hcpt hsub hf hg hfr
  have hfc : ContinuousOn f (closure D) := hf.continuousOn.mono hsub
  have hgc : ContinuousOn g (closure D) := hg.continuousOn.mono hsub
  have hφ : ContinuousOn (modulusGap f g) (closure D) := hfc.norm.sub hgc.norm
  have hfrcpt : IsCompact (frontier D) :=
    hcpt.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpos : ∀ z ∈ frontier D, 0 < modulusGap f g z := by
    intro z hz
    have := hfr z hz
    simp only [modulusGap]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hcl : IsClosed (localization D f g) :=
      hφ.preimage_isClosed_of_isClosed isClosed_closure
        (isClosed_Iic (a := sInf (modulusGap f g '' frontier D) / 2))
    exact hcpt.of_isClosed_subset hcl (fun z hz => hz.1)
  · intro z hz
    by_contra hzD
    have hzfr : z ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hz.1, hzD⟩
    obtain ⟨p, hp, hmin⟩ := hfrcpt.exists_isMinOn ⟨z, hzfr⟩ (hφ.mono frontier_subset_closure)
    have hleast : IsLeast (modulusGap f g '' frontier D) (modulusGap f g p) :=
      ⟨⟨p, hp, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact isMinOn_iff.mp hmin w hw⟩
    have h1 := hleast.csInf_eq
    have h2 : modulusGap f g z ≤ sInf (modulusGap f g '' frontier D) / 2 := hz.2
    have h3 := isMinOn_iff.mp hmin z hzfr
    have h4 := hpos p hp
    rw [h1] at h2
    linarith
  · intro z hzD hz0
    have hnn : 0 ≤ sInf (modulusGap f g '' frontier D) := by
      apply Real.sInf_nonneg
      rintro _ ⟨w, hw, rfl⟩
      exact (hpos w hw).le
    have hzero : modulusGap f g z = 0 := by
      have : f z = -g z := eq_neg_of_add_eq_zero_left hz0
      simp [modulusGap, this]
    refine ⟨subset_closure hzD, ?_⟩
    show modulusGap f g z ≤ sInf (modulusGap f g '' frontier D) / 2
    rw [hzero]
    linarith
