import OMAStatements.S_mo_249345

open OMA.S_mo_249345

theorem OMA.solution : type_of% @OMA.S_mo_249345.main := by
  refine ⟨⟨![0, 1, 1, 2, 2, 2], by decide +kernel⟩, by decide +kernel,
    ⟨![0, 1, 2, 0, 1, 2], by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
