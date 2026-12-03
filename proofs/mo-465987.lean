import OMAStatements.S_mo_465987

theorem OMA.solution : type_of% @OMA.S_mo_465987.main := by
  intro p p' p'' t
  simp only [OMA.S_mo_465987.Qform, OMA.S_mo_465987.plucker]
  simp
  ring
