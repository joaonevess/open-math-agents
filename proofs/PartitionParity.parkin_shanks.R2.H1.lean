import OMAReductions.R_PartitionParity_parkin_shanks_R2

namespace A5PP

open Filter

lemma dens (S : Set ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * (((S ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) :
    S.HasDensity (1 / 2) := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h k
  refine ⟨max N 1, fun b hb => ?_⟩
  have hbN : N ≤ b := le_of_max_le_left hb
  have hb1 : 1 ≤ b := le_of_max_le_right hb
  have key := hN b hbN
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, Set.ncard_Iio_nat]
  rw [Real.dist_eq]
  have hbR : (0:ℝ) < b := by exact_mod_cast hb1
  have key' : ((k:ℝ) + 1) * |2 * ((S ∩ Set.Iio b).ncard : ℝ) - b| < 2 * b := by
    simp only [one_mul] at key
    exact_mod_cast key
  have hrw : ((S ∩ Set.Iio b).ncard : ℝ) / b - 1 / 2
      = (2 * ((S ∩ Set.Iio b).ncard : ℝ) - b) / (2 * b) := by
    have hb0 : (b:ℝ) ≠ 0 := hbR.ne'
    field_simp <;> ring
  rw [hrw, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * b), div_lt_iff₀ (by positivity)]
  have hk1 : 1 < ε * ((k:ℝ) + 1) := by
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  nlinarith [abs_nonneg (2 * ((S ∩ Set.Iio b).ncard : ℝ) - b)]

end A5PP

theorem OMA.solution : OMA.R_PartitionParity_parkin_shanks_R2.H1 := by
  rintro ⟨h1, h2⟩
  exact ⟨A5PP.dens _ h1, A5PP.dens _ h2⟩
