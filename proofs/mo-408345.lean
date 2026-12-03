import OMAStatements.S_mo_408345

theorem OMA.solution : type_of% @OMA.S_mo_408345.main := by
  intro C D _ _ F U adj A A' B i f r
  rw [← CategoryTheory.Adjunction.homEquiv_naturality_left_symm]
  exact ((adj.homEquiv A B).symm.injective.eq_iff).symm
