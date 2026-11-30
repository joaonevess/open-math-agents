import OMAReductions.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_FermatCatalanConjecture_fermat_catalan_variants_darmon_granville_R1_H2_R1_H2_R1.H1 := by
  intro m n hm hn hineq
  exfalso
  subst hm
  have hnpos : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : (0:ℝ) < 1 / (n:ℝ) := by positivity
  push_cast at hineq
  linarith
