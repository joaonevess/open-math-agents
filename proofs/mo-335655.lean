import OMAStatements.S_mo_335655

theorem OMA.solution : type_of% @OMA.S_mo_335655.main := by
  intro h
  have key := h 1 (-2) 1 1 0 (Finsupp.single (-1, 1) 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_
  · have := key.2
    have h2 := congrArg (fun f => f (-1, 1)) this
    simp at h2
  · intro i j hij
    simp at hij
  · intro i j hij
    simp only [Finsupp.single_apply] at hij
    split_ifs at hij with h3
    · simp only [Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      norm_num
    · exact absurd rfl hij
  · refine ⟨-2, by norm_num, ?_⟩
    unfold OMA.S_mo_335655.jac
    rw [add_zero]
    rw [Finsupp.sum_single_index (by simp)]
    rw [Finsupp.sum_add_index' (by simp) (by intros; simp [Finsupp.single_add, mul_add, add_mul])]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    norm_num
