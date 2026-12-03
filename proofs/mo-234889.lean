import OMAStatements.S_mo_234889

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro P _
  have h1 : OMA.S_mo_234889.delta P =
      OMA.S_mo_234889.colSum P 0 - OMA.S_mo_234889.rowSum P 0 := by
    simp [OMA.S_mo_234889.delta, OMA.S_mo_234889.colSum, OMA.S_mo_234889.rowSum]
  have h2 : OMA.S_mo_234889.delta P =
      OMA.S_mo_234889.rowSum P 1 - OMA.S_mo_234889.colSum P 1 := by
    simp [OMA.S_mo_234889.delta, OMA.S_mo_234889.colSum, OMA.S_mo_234889.rowSum]
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2]; simp
