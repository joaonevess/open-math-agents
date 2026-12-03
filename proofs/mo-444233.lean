import OMAStatements.S_mo_444233

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444233.main) := by
  intro h
  obtain ⟨u, v, h1, h2, h3⟩ := h 2 3 (by norm_num) (by norm_num) (by norm_num)
  push_cast at h1 h2 h3
  omega
