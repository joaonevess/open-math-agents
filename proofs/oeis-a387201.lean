import OMAStatements.S_oeis_a387201

theorem OMA.solution : type_of% @OMA.S_oeis_a387201.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [OMA.S_oeis_a387201.center]
  · norm_num [OMA.S_oeis_a387201.center]
  · norm_num [OMA.S_oeis_a387201.center]
  · decide +kernel
