import OMAStatements.S_oeis_a113543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a113543.main) := by
  intro h
  have h2 := h 2
  revert h2
  decide
