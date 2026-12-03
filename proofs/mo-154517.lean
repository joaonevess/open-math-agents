import OMAStatements.S_mo_154517
import Mathlib

namespace ZetaAux
open MeasureTheory OMA.S_mo_154517

noncomputable def nu : Measure ℝ :=
  ENNReal.ofReal (1 / 4) • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 / 2) • Measure.dirac (1 : ℝ) +
    ENNReal.ofReal (1 / 4) • Measure.dirac (2 : ℝ)

lemma nu_apply (s : Set ℝ) (hs : MeasurableSet s) :
    nu s = ENNReal.ofReal (1 / 4) * s.indicator 1 0 + ENNReal.ofReal (1 / 2) * s.indicator 1 1 +
      ENNReal.ofReal (1 / 4) * s.indicator 1 2 := by
  simp [nu, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs]

lemma nu_prob : IsProbabilityMeasure nu := by
  refine ⟨?_⟩
  rw [nu_apply _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma nu_integrable (f : ℝ → ℝ) : Integrable f nu := by
  unfold nu
  refine Integrable.add_measure (Integrable.add_measure ?_ ?_) ?_ <;>
  exact (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

lemma nu_integral (f : ℝ → ℝ) :
    ∫ x, f x ∂nu = 1 / 4 * f 0 + 1 / 2 * f 1 + 1 / 4 * f 2 := by
  have hi : ∀ (c : ENNReal) (a : ℝ), c ≠ ⊤ → Integrable f (c • Measure.dirac a) :=
    fun c a hc => (integrable_dirac enorm_lt_top).smul_measure hc
  unfold nu
  rw [integral_add_measure ((hi _ _ ENNReal.ofReal_ne_top).add_measure (hi _ _ ENNReal.ofReal_ne_top))
    (hi _ _ ENNReal.ofReal_ne_top), integral_add_measure (hi _ _ ENNReal.ofReal_ne_top)
    (hi _ _ ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal]

lemma nu_ae : ∀ᵐ z ∂nu, 0 ≤ z := by
  have hm : MeasurableSet {z : ℝ | ¬ 0 ≤ z} := (measurableSet_Ici (a := (0 : ℝ))).compl
  have h : nu {z : ℝ | ¬ 0 ≤ z} = 0 := by
    rw [nu_apply _ hm]
    simp [Set.indicator_apply]
  exact MeasureTheory.ae_iff.mpr h

lemma nu_median (r : ℝ) : IsMedian nu r ↔ r = 1 := by
  unfold IsMedian
  rw [nu_apply _ measurableSet_Iic, nu_apply _ measurableSet_Ici]
  have key : ¬ ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (1 / 4) := by
    rw [ENNReal.ofReal_le_ofReal_iff (by norm_num)]
    norm_num
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy r 1 with h | h | h
    · exfalso
      apply key
      refine le_trans h1 ?_
      have a1 : ¬ (1 ≤ r) := not_le.mpr h
      have a2 : ¬ (2 ≤ r) := by linarith
      simp [Set.indicator_apply, a1, a2]
      split_ifs <;> simp
    · exact h
    · exfalso
      apply key
      refine le_trans h2 ?_
      have a1 : ¬ (r ≤ 1) := not_le.mpr h
      have a2 : ¬ (r ≤ 0) := by linarith
      simp [Set.indicator_apply, a1, a2]
      split_ifs <;> simp
  · rintro rfl
    constructor
    · simp [Set.indicator_apply]
    · simp [Set.indicator_apply]

lemma mu_median (r : ℝ) : IsMedian (Measure.dirac (1 : ℝ)) r ↔ r = 1 := by
  unfold IsMedian
  rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ici]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Set.indicator_apply, not_le.mpr h] at h1
    · simp [Set.indicator_apply, not_le.mpr h] at h2
  · rintro rfl
    simp [Set.indicator_apply]

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154517.main) := by
  intro h
  have := h 1 one_pos (MeasureTheory.Measure.dirac (1 : ℝ)) ZetaAux.nu inferInstance ZetaAux.nu_prob
    (by rw [MeasureTheory.ae_dirac_eq]; simp) ZetaAux.nu_ae
    (MeasureTheory.integrable_dirac enorm_lt_top) (ZetaAux.nu_integrable _)
    (by
      rw [MeasureTheory.integral_dirac, ZetaAux.nu_integral]
      norm_num)
    ⟨1, ZetaAux.mu_median, ZetaAux.nu_median⟩ (1 / 2) (by norm_num)
  unfold OMA.S_mo_154517.expectedPopulation at this
  rw [MeasureTheory.integral_dirac, ZetaAux.nu_integral] at this
  norm_num [min_def] at this
