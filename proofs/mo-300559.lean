import OMAStatements.S_mo_300559

theorem OMA.solution : type_of% @OMA.S_mo_300559.main := by
  refine ⟨!![13, 3; 3, 13], ![![1/4, 3/4], ![1/2, 1/2], ![3/4, 1/4]], ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  · intro i j h
    have h0 := congrFun h 0
    fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> norm_num at h0
  · intro j
    fin_cases j
    · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, 10, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, 8, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · refine ⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num, 10, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
