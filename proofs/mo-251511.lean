import OMAStatements.S_mo_251511

open MeasureTheory ProbabilityTheory Set

namespace ZetaAux251511

theorem cdf_neg (c : ℝ) : cdf (gaussianReal 0 1) (-c) = 1 - cdf (gaussianReal 0 1) c := by
  set μ := gaussianReal 0 1 with hμ
  have hna : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  have hmap : μ.map (fun x : ℝ => -x) = μ := by
    rw [hμ, gaussianReal_map_neg]; simp
  have h1 : μ.real (Iic (-c)) = μ.real (Ici c) := by
    have : μ.real (Iic (-c)) = (μ.map (fun x : ℝ => -x)).real (Iic (-c)) := by rw [hmap]
    rw [this, measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic]
    congr 2
    ext z
    simp
  have h2 : μ.real (Ici c) = 1 - μ.real (Iic c) := by
    have hc : μ.real (Ici c) = μ.real (Iio c)ᶜ := by
      rw [compl_Iio]
    have h3 : μ.real (Iio c)ᶜ = 1 - μ.real (Iio c) := by
      rw [probReal_compl_eq_one_sub measurableSet_Iio]
    have h4 : μ.real (Iio c) = μ.real (Iic c) := measureReal_congr Iio_ae_eq_Iic
    rw [hc, h3, h4]
  rw [cdf_eq_real, cdf_eq_real, h1, h2]

end ZetaAux251511

theorem OMA.solution : type_of% @OMA.S_mo_251511.main := by
  intro x
  set μ := gaussianReal 0 1 with hμ
  have hna : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  set c := Real.exp (x / 2) with hcdef
  have hc : 0 < c := Real.exp_pos _
  have hcc : c ^ 2 = Real.exp x := by
    rw [hcdef, sq, ← Real.exp_add]; congr 1; ring
  have hS : {z : ℝ | Real.log (z ^ 2) ≤ x} =ᵐ[μ] Icc (-c) c := by
    have hz0 : ∀ᵐ z ∂μ, z ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hz0] with z hz
    apply propext
    have hz2 : 0 < z ^ 2 := by positivity
    show Real.log (z ^ 2) ≤ x ↔ z ∈ Icc (-c) c
    rw [Real.log_le_iff_le_exp hz2, ← hcc, sq_le_sq, abs_of_pos hc, abs_le]
    simp [Set.mem_Icc]
  rw [measureReal_congr hS]
  have hI : Iic c = Iio (-c) ∪ Icc (-c) c := by
    ext z
    simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    constructor
    · intro h
      by_cases h' : z < -c
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.mp h', h⟩
    · rintro (h | h)
      · linarith
      · exact h.2
  have hdisj : Disjoint (Iio (-c)) (Icc (-c) c) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    exact absurd hz'.1 (not_le.mpr hz)
  have h1 : μ.real (Iic c) = μ.real (Iio (-c)) + μ.real (Icc (-c) c) := by
    rw [hI]
    exact measureReal_union hdisj measurableSet_Icc
  have h2 : μ.real (Iio (-c)) = μ.real (Iic (-c)) := measureReal_congr Iio_ae_eq_Iic
  have h3 := ZetaAux251511.cdf_neg c
  rw [cdf_eq_real, cdf_eq_real] at h3
  rw [cdf_eq_real]
  rw [h2] at h1
  linarith
