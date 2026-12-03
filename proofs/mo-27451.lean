import OMAStatements.S_mo_27451

open OMA.S_mo_27451

theorem OMA.solution : type_of% @OMA.S_mo_27451.main := by
  constructor
  · intro n m P r x y _
    constructor
    · intro h i
      obtain ⟨h1, h2⟩ := h i
      refine ⟨h1, ?_⟩
      rw [div_eq_iff h1.ne'] at h2
      rw [h2]; ring
    · intro h i
      obtain ⟨h1, h2⟩ := h i
      refine ⟨h1, ?_⟩
      rw [div_eq_iff h1.ne']
      linarith
  · refine ⟨2, 1, fun _ => Finset.univ, fun _ => 1/2, ![1, 0], ![1, 1], ![0, 1], ![1, 1], 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; fin_cases p <;> norm_num
    · intro p; fin_cases p <;> norm_num
    · intro i; simp [Fin.sum_univ_two] <;> norm_num
    · intro i; simp [Fin.sum_univ_two] <;> norm_num
    · simp
    · simp
    · simp
