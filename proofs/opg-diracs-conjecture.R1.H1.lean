import OMAReductions.R_opg_diracs_conjecture_R1

theorem OMA.solution : OMA.R_opg_diracs_conjecture_R1.H1 := by
  unfold OMA.R_opg_diracs_conjecture_R1.H1
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ) / 2, fun P hP => ?_⟩
  obtain ⟨p, hp, h⟩ := hC P hP
  refine ⟨p, hp, ?_⟩
  have h' : (P.card : ℝ) ≤ 2 * (OMA.S_opg_diracs_conjecture.linesThrough P p : ℝ) + C := by
    exact_mod_cast h
  linarith
