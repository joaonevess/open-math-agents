import OMAReductions.R_RiemannZetaValues_irrational_nine_R1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R1.H2 := by
  unfold OMA.R_RiemannZetaValues_irrational_nine_R1.H2
  rintro ⟨x, hx, he⟩
  exact ⟨x, hx.irrational, he⟩
