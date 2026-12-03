import OMAStatements.S_mo_461163

theorem OMA.solution : type_of% @OMA.S_mo_461163.main := by
  refine ⟨⟨0, 0, 0, ⟨1, one_pos, fun x y => by simp⟩, ?_⟩, ⟨-1, ⟨1, one_pos, ?_⟩, ?_⟩⟩
  · rintro ⟨p, hp, h⟩
    have := h 0 (by simp)
    simp at this
  · intro D _ h01 _
    rw [h01]; norm_num
  · rintro ⟨p, hp, h⟩
    have := h !![0, 1; 1, 0] (by
      intro x y
      simp [Matrix.of_apply]
      nlinarith [sq_nonneg x])
    simp at this
