import OMAStatements.S_mo_273697

namespace ZetaAux
open PowerSeries

lemma const_subst (u g : PowerSeries ℝ) (hg0 : constantCoeff g = 0) :
    constantCoeff (u.subst g) = constantCoeff u := by
  have ha : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  have h1 : u = (u - C (constantCoeff u)) + C (constantCoeff u) := by ring
  have h2 : constantCoeff (subst g (u - C (constantCoeff u))) = 0 :=
    constantCoeff_subst_eq_zero hg0 _ (by simp)
  conv_lhs => rw [h1, subst_add ha]
  rw [map_add, h2, zero_add, subst_C]
  rfl

lemma subst_self_form (g : PowerSeries ℝ) (hg0 : constantCoeff g = 0) (hg : g ≠ 0) :
    ∃ (m : ℕ) (w : PowerSeries ℝ), constantCoeff w ≠ 0 ∧ g.subst g = X ^ (m * m) * w := by
  have ha : HasSubst g := HasSubst.of_constantCoeff_zero' hg0
  obtain ⟨m, u, hgu, hu0⟩ : ∃ (m : ℕ) (u : PowerSeries ℝ), X ^ m * u = g ∧ constantCoeff u ≠ 0 :=
    ⟨g.order.toNat, divXPowOrder g, X_pow_order_mul_divXPowOrder, by
      rw [constantCoeff_divXPowOrder]; exact coeff_order hg⟩
  have hsub : g.subst g = g ^ m * u.subst g := by
    calc g.subst g = (X ^ m * u).subst g := by rw [hgu]
      _ = g ^ m * u.subst g := by rw [subst_mul ha, subst_pow ha, subst_X ha]
  have hcu : constantCoeff (u.subst g) = constantCoeff u := const_subst u g hg0
  refine ⟨m, u ^ m * u.subst g, ?_, ?_⟩
  · rw [map_mul, map_pow, hcu]; exact mul_ne_zero (pow_ne_zero _ hu0) hu0
  · have hgm : g ^ m = X ^ (m * m) * u ^ m := by
      conv_lhs => rw [← hgu]
      rw [mul_pow, ← pow_mul]
    rw [hsub, hgm]
    ring

lemma ss0 : coeff 0 (OMA.S_mo_273697.shiftedSine) = 0 := by
  simp only [OMA.S_mo_273697.shiftedSine, map_sub, coeff_rescale, coeff_one]
  simp [PowerSeries.cos]
lemma ss1 : coeff 1 (OMA.S_mo_273697.shiftedSine) = 0 := by
  simp only [OMA.S_mo_273697.shiftedSine, map_sub, coeff_rescale, coeff_one]
  simp [PowerSeries.cos]
lemma ss2 : coeff 2 (OMA.S_mo_273697.shiftedSine) ≠ 0 := by
  simp only [OMA.S_mo_273697.shiftedSine, map_sub, coeff_rescale, coeff_one]
  simp [PowerSeries.cos, Nat.factorial]

lemma subst_zero_self : (0 : PowerSeries ℝ).subst (0 : PowerSeries ℝ) = 0 := by
  have ha : HasSubst (0 : PowerSeries ℝ) := HasSubst.zero'
  have := subst_sub ha (0 : PowerSeries ℝ) 0
  simpa using this
end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273697.main) := by
  rintro ⟨F, h0, hX, h1, hadd⟩
  have hhalf := hadd (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, h1] at hhalf
  have hg0 : PowerSeries.constantCoeff (F (1 / 2)) = 0 := h0 _ (by norm_num)
  generalize F (1 / 2) = g at hhalf hg0
  by_cases hgz : g = 0
  · subst hgz
    rw [ZetaAux.subst_zero_self] at hhalf
    have := ZetaAux.ss2
    rw [hhalf] at this
    simp at this
  · obtain ⟨m, w, hw, hform⟩ := ZetaAux.subst_self_form g hg0 hgz
    rw [hform] at hhalf
    have hc : ∀ i, PowerSeries.coeff i OMA.S_mo_273697.shiftedSine =
        if m * m ≤ i then PowerSeries.coeff (i - m * m) w else 0 := by
      intro i
      rw [hhalf, PowerSeries.coeff_X_pow_mul']
    have hw0 : PowerSeries.coeff 0 w ≠ 0 := by
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases lt_trichotomy (m * m) 2 with h | h | h
    · have hm : m * m = 0 ∨ m * m = 1 := by omega
      rcases hm with hm | hm
      · have := hc 0
        rw [hm] at this
        simp at this
        exact hw (by rw [← this]; simpa using ZetaAux.ss0)
      · have := hc 1
        rw [hm] at this
        simp at this
        exact hw (by rw [← this]; exact ZetaAux.ss1)
    · have : m ≤ 1 ∨ 2 ≤ m := by omega
      rcases this with h' | h'
      · have : m * m ≤ 1 := by nlinarith
        omega
      · have : 4 ≤ m * m := by nlinarith
        omega
    · have := hc 2
      rw [if_neg (by omega)] at this
      exact ZetaAux.ss2 this
