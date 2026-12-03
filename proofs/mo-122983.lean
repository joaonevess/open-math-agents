import OMAStatements.S_mo_122983

namespace ZetaAux

open MeasureTheory

noncomputable def two (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - a) • Measure.dirac (0 : ℝ) + ENNReal.ofReal a • Measure.dirac (1 : ℝ)

lemma integral_two (f : ℝ → ℝ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∫ x, f x ∂(two a) = (1 - a) * f 0 + a * f 1 := by
  unfold two
  have h0 : Integrable f (Measure.dirac (0 : ℝ)) := integrable_dirac enorm_lt_top
  have h1 : Integrable f (Measure.dirac (1 : ℝ)) := integrable_dirac enorm_lt_top
  rw [integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
    (h1.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal ha0]
  simp

lemma two_prob (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsProbabilityMeasure (two a) := by
  refine ⟨?_⟩
  unfold two
  simp only [Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) ha0]
  simp

lemma mul_log_div (x m : ℝ) (hm : m ≠ 0) :
    x * Real.log (x / m) = x * Real.log x - x * Real.log m := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hm]; ring

lemma kl_le (x m : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    OMA.S_mo_122983.klBern x m ≤ -x * Real.log m - (1 - x) * Real.log (1 - m) := by
  unfold OMA.S_mo_122983.klBern
  have hnn := Real.binEntropy_nonneg hx0 hx1
  unfold Real.binEntropy at hnn
  rw [Real.log_inv, Real.log_inv] at hnn
  have hl1 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hl2 : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
  rcases hm0.eq_or_lt with h0 | h0
  · subst h0
    simp only [div_zero, Real.log_zero, mul_zero, zero_add, sub_zero, div_one, Real.log_one,
      neg_zero, zero_sub, neg_mul, neg_neg]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - x) (by linarith : 0 ≤ -Real.log (1 - x))]
  · rcases hm1.eq_or_lt with h1 | h1
    · subst h1
      simp only [sub_self, div_zero, Real.log_zero, mul_zero, add_zero, Real.log_one, neg_zero,
        zero_sub, neg_mul, sub_zero, div_one, one_mul, mul_one, neg_neg]
      nlinarith [mul_nonneg hx0 (by linarith : 0 ≤ -Real.log x)]
    · rw [mul_log_div x m h0.ne', mul_log_div (1 - x) (1 - m) (by linarith)]
      nlinarith

end ZetaAux

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_122983.main := by
  intro a ha
  obtain ⟨ha0, ha1⟩ := ha
  have hprob : IsProbabilityMeasure (ZetaAux.two a) := ZetaAux.two_prob a ha0 ha1
  have hmean : OMA.S_mo_122983.mean (ZetaAux.two a) = a := by
    unfold OMA.S_mo_122983.mean
    rw [ZetaAux.integral_two (fun x => x) a ha0 ha1]
    ring
  refine ⟨⟨ZetaAux.two a, ⟨hprob, ?_, hmean⟩, ?_⟩, ?_⟩
  · unfold ZetaAux.two
    have hm : MeasurableSet (Set.Icc (0 : ℝ) 1)ᶜ := measurableSet_Icc.compl
    simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hm]
    simp
  · unfold OMA.S_mo_122983.mutualInfo
    rw [hmean, ZetaAux.integral_two _ a ha0 ha1]
    unfold OMA.S_mo_122983.klBern Real.binEntropy
    simp only [zero_div, Real.log_zero, mul_zero, zero_add, sub_zero, one_mul, div_one,
      sub_self, zero_mul, add_zero, one_div, Real.log_inv]
    ring
  · rintro I ⟨μ, ⟨hμ, hsupp, hm⟩, rfl⟩
    have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (0 : ℝ) 1 := by
      have h : {x : ℝ | ¬ x ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ := rfl
      rw [ae_iff, h]
      exact hsupp
    have hint : Integrable (fun x : ℝ => x) μ := by
      refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hm' : ∫ x, x ∂μ = a := hm
    unfold OMA.S_mo_122983.mutualInfo
    rw [hm]
    by_cases hk : Integrable (fun x => OMA.S_mo_122983.klBern x a) μ
    · have hI1 : Integrable (fun x : ℝ => -x * Real.log a) μ := hint.neg.mul_const _
      have hI2 : Integrable (fun x : ℝ => (1 - x) * Real.log (1 - a)) μ :=
        ((integrable_const (1 : ℝ)).sub hint).mul_const _
      calc ∫ x, OMA.S_mo_122983.klBern x a ∂μ
          ≤ ∫ x, (-x * Real.log a - (1 - x) * Real.log (1 - a)) ∂μ := by
            refine integral_mono_ae hk (hI1.sub hI2) ?_
            filter_upwards [hae] with x hx
            exact ZetaAux.kl_le x a hx.1 hx.2 ha0 ha1
        _ = Real.binEntropy a := by
            rw [integral_sub hI1 hI2, integral_mul_const, integral_mul_const, integral_neg,
              integral_sub (integrable_const (1 : ℝ)) hint, hm']
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            unfold Real.binEntropy
            rw [Real.log_inv, Real.log_inv]
            ring
    · rw [integral_undef hk]
      exact Real.binEntropy_nonneg ha0 ha1
