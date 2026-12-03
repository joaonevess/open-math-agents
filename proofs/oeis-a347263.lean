import OMAStatements.S_oeis_a347263

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347263.main) := by
  intro h
  have h2 := h.2 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)
    (by intro j h1 h2; omega)
  omega
