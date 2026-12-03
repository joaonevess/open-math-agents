import OMAStatements.S_mo_340012

theorem OMA.solution : type_of% @OMA.S_mo_340012.main := by
  intro L _ γ r a0 a1 b0 b1 h2 hr hr0
  subst hr
  refine ⟨?_, ?_⟩
  · intro x0 y0 x1 y1 h0 h1
    unfold OMA.S_mo_340012.Eset OMA.S_mo_340012.aE OMA.S_mo_340012.bE at h0
    unfold OMA.S_mo_340012.Eset OMA.S_mo_340012.aE1 OMA.S_mo_340012.bE1 at h1
    refine ⟨?_, ?_⟩
    · unfold OMA.S_mo_340012.Wset
      constructor
      · field_simp
        linear_combination 4 * h0 + 4 * h1
      · field_simp
        linear_combination 4 * h0 - 4 * h1
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · intro u0 u1 v0 v1 hW
    unfold OMA.S_mo_340012.Wset at hW
    obtain ⟨hW1, hW2⟩ := hW
    refine ⟨?_, ?_, ?_⟩
    · unfold OMA.S_mo_340012.Eset OMA.S_mo_340012.aE OMA.S_mo_340012.bE
      linear_combination hW1 + r * hW2
    · unfold OMA.S_mo_340012.Eset OMA.S_mo_340012.aE1 OMA.S_mo_340012.bE1
      linear_combination hW1 - r * hW2
    · dsimp only
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
