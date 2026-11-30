import OMAReductions.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1

theorem OMA.solution : OMA.R_RiemannHypothesis_li_criterion_rhs_R1_H1_R1.H1 := by
  intro h ρ hρ
  obtain ⟨h0, h1, him, hz⟩ := hρ
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hc : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by rw [riemannZeta_conj, hz, map_zero]
    have hne : ∀ n : ℕ, (starRingEnd ℂ) ρ ≠ -n := by
      intro n hn
      have h2 := congrArg Complex.re hn
      simp only [Complex.conj_re, Complex.neg_re, Complex.natCast_re] at h2
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hne1 : (starRingEnd ℂ) ρ ≠ 1 := by
      intro hn
      have h2 := congrArg Complex.im hn
      simp only [Complex.conj_im, Complex.one_im] at h2
      linarith
    have hf := riemannZeta_one_sub hne hne1
    rw [hc, mul_zero] at hf
    refine h (1 - (starRingEnd ℂ) ρ) ?_ ?_ ?_ hf
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith
    · simp only [Complex.sub_im, Complex.one_im, Complex.conj_im]; linarith
  · exact heq
  · exact absurd hz (h ρ hgt h1 him)
