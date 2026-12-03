import OMAStatements.S_mo_510933

open OMA.S_mo_510933

theorem OMA.solution : type_of% @OMA.S_mo_510933.main := by
  refine ⟨3, 5, by norm_num, by norm_num, ![14068, 6237, 5027], ![14132, 220], ?_⟩
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  simp [Fin.sum_univ_succ]
