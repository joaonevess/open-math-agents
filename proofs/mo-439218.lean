import OMAStatements.S_mo_439218

theorem OMA.solution : type_of% @OMA.S_mo_439218.main := by
  intro c₀ c₁ c₂ a ω t
  have h : Real.cos (2 * (ω * t)) = 2 * Real.cos (ω * t) ^ 2 - 1 := Real.cos_two_mul _
  rw [h]
  ring
