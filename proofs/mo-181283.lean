import OMAStatements.S_mo_181283

theorem OMA.solution : type_of% @OMA.S_mo_181283.main := by
  intro a b c d x y hdet ⟨h1, h2⟩
  unfold OMA.S_mo_181283.T at h1
  unfold OMA.S_mo_181283.Tx at h2
  have hu : a * Real.cos y + b * Real.sin y = 0 := by
    linear_combination (Real.cos x) * h1 - (Real.sin x) * h2
      - (a * Real.cos y + b * Real.sin y) * (Real.sin_sq_add_cos_sq x)
  have hv : c * Real.cos y + d * Real.sin y = 0 := by
    linear_combination (Real.sin x) * h1 + (Real.cos x) * h2
      - (c * Real.cos y + d * Real.sin y) * (Real.sin_sq_add_cos_sq x)
  have hcos : (a * d - b * c) * Real.cos y = 0 := by
    linear_combination d * hu - b * hv
  have hsin : (a * d - b * c) * Real.sin y = 0 := by
    linear_combination a * hv - c * hu
  have hc : Real.cos y = 0 := by
    rcases mul_eq_zero.mp hcos with h | h
    · exact absurd h hdet
    · exact h
  have hs : Real.sin y = 0 := by
    rcases mul_eq_zero.mp hsin with h | h
    · exact absurd h hdet
    · exact h
  have := Real.sin_sq_add_cos_sq y
  rw [hc, hs] at this
  norm_num at this
