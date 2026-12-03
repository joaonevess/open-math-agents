import OMAStatements.S_mo_408624

open MeasureTheory OMA.S_mo_408624

theorem OMA.solution : type_of% @OMA.S_mo_408624.main := by
  intro Ω _ dx n stat carrier theta psi hstat hcar μ
  have hexp : Measurable fun x => ENNReal.ofReal (Real.exp (carrier x)) :=
    (Real.measurable_exp.comp hcar).ennreal_ofReal
  have htilt : Measurable (tilt theta psi) := by
    unfold tilt
    fun_prop
  refine ⟨fun S hS => ?_, ?_⟩
  · simp only [μ]
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS)]
  · refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hstat hS, withDensity_apply _ (hstat hS), withDensity_apply _ hS]
    simp only [μ]
    rw [Measure.restrict_map hstat hS, lintegral_map htilt hstat,
      restrict_withDensity (hstat hS),
      lintegral_withDensity_eq_lintegral_mul₀ (g := fun a => tilt theta psi (stat a)) hexp.aemeasurable
        (htilt.comp hstat).aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, tilt]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
