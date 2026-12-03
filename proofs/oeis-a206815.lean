import OMAStatements.S_oeis_a206815

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a206815.main) := by
  intro h
  have h35 := (h 35 (by norm_num)).1
  have : OMA.S_oeis_a206815.squareSolutions 35 = 8 := by
    decide +kernel
  rw [this] at h35
  simp at h35
