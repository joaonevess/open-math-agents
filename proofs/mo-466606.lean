import OMAStatements.S_mo_466606

theorem OMA.solution : type_of% @OMA.S_mo_466606.main := by
  ext x
  constructor
  · intro _
    exact ZFSet.exists_mem_vonNeumann x
  · rintro ⟨o, ho⟩
    exact ⟨_, ho⟩
