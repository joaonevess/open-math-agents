import OMAStatements.S_mo_86096

theorem OMA.solution : type_of% @OMA.S_mo_86096.main := by
  intro N hN χ hχ hne
  rintro ⟨χ', h1, h2⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
  have hγ : (!![(1 : ℤ), 2 * b; 0, 1]) ∈ OMA.S_mo_86096.Gamma1 N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
  have hδ : (!![(1 : ℤ), b; 0, 1]) ∈ OMA.S_mo_86096.Gamma1 N := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
  have hα : (!![(1 : ℤ), 0; 0, 2]) ∈ OMA.S_mo_86096.Delta N := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
  have hcomm : (!![(1 : ℤ), 0; 0, 2]) * !![(1 : ℤ), 2 * b; 0, 1] =
      !![(1 : ℤ), b; 0, 1] * !![(1 : ℤ), 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have e1 := h2 _ hα _ hγ _ hδ hcomm
  have e2 := h1 _ hδ
  rw [e2] at e1
  simp at e1
  have h3 : χ ((2 * b : ℤ) : ZMod N) = χ (b : ZMod N) * χ (b : ZMod N) := by
    rw [← hχ]; congr 1; push_cast; ring
  simp at h3
  rw [← e1] at h3
  apply hx
  have := mul_left_cancel (a := χ (b : ZMod N)) (b := χ (b : ZMod N)) (c := 1) (by simpa using h3.symm)
  exact this
