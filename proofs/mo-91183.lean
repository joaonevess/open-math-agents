import OMAStatements.S_mo_91183

open OMA.S_mo_91183 in
theorem OMA.solution : type_of% @OMA.S_mo_91183.main := by
  refine ⟨![(2, 0), (0, 1), (3/2, 5)], ![4/5, 0, 3/5], ![2, 0, 3/2], 5, 1, ?_, by norm_num, ?_, by norm_num, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [Prod.ext_iff] at h ⊢
  · simp [Fin.sum_univ_three]; norm_num
  · intro i
    fin_cases i <;> simp [column] <;> norm_num
  · simp [loss, column, Fin.sum_univ_three]
  · have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    have e : loss (column ![(2, 0), (0, 1), (3/2, 5)]) (fun i => (![4/5, 0, 3/5] : Fin 3 → ℝ) i * Real.sqrt 5)
        = (4 - 4/5 * Real.sqrt 5 * (4/5 * Real.sqrt 5))^2 + (0 - 0)^2
          + (3 - 3/5 * Real.sqrt 5 * (4/5 * Real.sqrt 5))^2 := by
      simp [loss, column, Fin.sum_univ_three]
      norm_num
    have h0 : loss (column ![(2, 0), (0, 1), (3/2, 5)]) ![2, 0, 3/2] = 0 := by
      simp [loss, column, Fin.sum_univ_three]
    rw [h0, e]
    have : 4 - 4/5 * Real.sqrt 5 * (4/5 * Real.sqrt 5) = 4/5 := by nlinarith
    rw [this]
    positivity

