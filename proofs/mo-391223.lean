import OMAStatements.S_mo_391223

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391223.main) := by
  rintro ⟨dlog, h⟩
  have h0 := h 3 10 3 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 := h 3 10 3 3 (by norm_num) (by norm_num) (by norm_num)
  norm_num at h0 h3
  omega
