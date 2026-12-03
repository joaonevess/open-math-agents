import OMAStatements.S_mo_263922

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_263922.main := by
  intro d hd u hu
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ ≠ 0 := by
    intro h
    exact Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.measure_univ_eq_zero.1 h)
  have : IsProbabilityMeasure (ProbabilityTheory.cond
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ) :=
    cond_isProbabilityMeasure hne
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
      inner ℝ (x : EuclideanSpace ℝ (Fin d)) u) := by fun_prop
  have hmeas := hcont.measurable.aemeasurable
    (μ := ProbabilityTheory.cond (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ)
  have hb : ∀ᵐ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ∂(ProbabilityTheory.cond
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ),
      inner ℝ (x : EuclideanSpace ℝ (Fin d)) u ∈ Set.Icc (-1 : ℝ) 1 := by
    refine Filter.Eventually.of_forall fun x => ?_
    have hx : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    have h1 := abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin d)) u
    rw [hx, hu] at h1
    constructor <;> linarith [abs_le.1 h1]
  have h := hasSubgaussianMGF_of_mem_Icc hmeas hb
  have hc : ((‖(1 : ℝ) - (-1)‖₊ / 2) ^ 2 : NNReal) = 1 := by
    apply NNReal.eq
    simp [Real.norm_eq_abs]
    norm_num
  rw [hc] at h
  exact h
