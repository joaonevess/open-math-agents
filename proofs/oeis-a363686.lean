import OMAStatements.S_oeis_a363686

theorem OMA.solution : type_of% @OMA.S_oeis_a363686.main := by
  intro n _ _
  refine ⟨1, le_refl _, ?_⟩
  have h : 2 ^ OMA.S_oeis_a363686.binaryCost (1 / 2) = 1 := by decide
  rw [h]
  exact Nat.modEq_one
