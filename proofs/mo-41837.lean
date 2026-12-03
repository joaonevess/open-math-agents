import OMAStatements.S_mo_41837

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_41837.main) := by
  intro h
  have := h 4 4 4 [1, 2, 3] 2 (by decide) (by decide) (by decide)
  omega
