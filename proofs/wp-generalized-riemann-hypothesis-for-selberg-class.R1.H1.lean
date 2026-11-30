import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open Complex

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro h2 a F hF s hs0 hs1 hFs
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, _hω, hfe⟩ := hF.2.2.2.1
    have hre : (1 - starRingEnd ℂ s).re = 1 - s.re := by simp
    have e1 := hfe (1 - starRingEnd ℂ s) (by rw [hre]; linarith) (by rw [hre]; linarith)
    have hss : 1 - starRingEnd ℂ (1 - starRingEnd ℂ s) = s := by simp
    simp only [hss, hFs, mul_zero, map_zero] at e1
    have hQne : (Q : ℂ) ^ (1 - starRingEnd ℂ s) ≠ 0 := by
      intro h
      rw [Complex.cpow_eq_zero_iff] at h
      exact (Complex.ofReal_ne_zero.mpr hQ.ne') h.1
    have hG : ∏ i, Gamma (lam i * (1 - starRingEnd ℂ s) + mu i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      apply Complex.Gamma_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.re_ofReal_mul, hre]
      have := hlam i
      have := hmu i
      have : 0 < 1 - s.re := by linarith
      positivity
    have hF' : F (1 - starRingEnd ℂ s) = 0 := by
      rcases mul_eq_zero.mp e1 with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hQne
        · exact absurd h hG
      · exact h
    exact h2 a F hF (1 - starRingEnd ℂ s) (by rw [hre]; linarith) (by rw [hre]; linarith) hF'
  · exact h2 a F hF s hgt hs1 hFs
