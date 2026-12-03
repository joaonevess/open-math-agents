import OMAStatements.S_mo_23404

open OMA.S_mo_23404 MeasureTheory

namespace ZetaAux

lemma unif_int1 : Integrable (fun x : ℝ => x) uniform := by
  unfold uniform
  have h : Integrable (fun x : ℝ => x) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    continuous_id.integrableOn_Ioc
  exact Integrable.smul_measure h (by simp)

lemma unif_int2 : Integrable (fun x : ℝ => x ^ 2) uniform := by
  unfold uniform
  have h : Integrable (fun x : ℝ => x ^ 2) (volume.restrict (Set.Ioc (-1 : ℝ) 1)) :=
    (continuous_pow 2).integrableOn_Ioc
  exact Integrable.smul_measure h (by simp)

lemma unif_mean : ∫ x, x ∂uniform = 0 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num)]
  simp

lemma unif_sq : ∫ x, x ^ 2 ∂uniform = 1 / 3 := by
  unfold uniform
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num)]
  simp [integral_pow]
  norm_num

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U h
  have hmeas : ∀ i, Measurable (fun w => U w i) := fun i => (h i).measurable
  have hmap : ∀ i, μ.map (fun w => U w i) = uniform := fun i => (h i).map_eq
  have hint1 : ∀ i, Integrable (fun w => U w i) μ := by
    intro i
    have := ZetaAux.unif_int1
    rw [← hmap i] at this
    exact (integrable_map_measure this.1 (hmeas i).aemeasurable).mp this
  have hint2 : ∀ i, Integrable (fun w => (U w i) ^ 2) μ := by
    intro i
    have := ZetaAux.unif_int2
    rw [← hmap i] at this
    exact (integrable_map_measure this.1 (hmeas i).aemeasurable).mp this
  have hmean : ∀ i, ∫ w, U w i ∂μ = 0 := by
    intro i
    have := ZetaAux.unif_mean
    rw [← hmap i] at this
    have e := integral_map (hmeas i).aemeasurable
      (continuous_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => x)
        (μ.map (fun w => U w i)))
    exact e.symm.trans this
  have hsq : ∀ i, ∫ w, (U w i) ^ 2 ∂μ = 1 / 3 := by
    intro i
    have := ZetaAux.unif_sq
    rw [← hmap i] at this
    have e := integral_map (hmeas i).aemeasurable
      ((continuous_pow 2).aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        (μ.map (fun w => U w i)))
    rw [e] at this
    exact this
  -- vector decomposition
  have hV : ∀ w, differences known target (U w) = differences known target 0 -
      ∑ i, U w i • EuclideanSpace.single (Sum.inr i : Fin k ⊕ Fin m) (1 : ℝ) := by
    intro w
    ext j
    rcases j with a | i
    · simp [differences]
    · simp [differences, Pi.single_apply]
  have hN : ∀ u : Fin m → ℝ, ‖differences known target u‖ ^ 2 =
      ∑ a, known a ^ 2 + ∑ i, (target i - u i) ^ 2 := by
    intro u
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    simp [differences]
  have hVfun : (fun w => differences known target (U w)) = fun w => differences known target 0 -
      ∑ i, U w i • EuclideanSpace.single (Sum.inr i : Fin k ⊕ Fin m) (1 : ℝ) := funext hV
  have hsumint : Integrable (fun w => ∑ i, U w i •
      EuclideanSpace.single (Sum.inr i : Fin k ⊕ Fin m) (1 : ℝ)) μ :=
    integrable_finsetSum _ (fun i _ => (hint1 i).smul_const _)
  have hVint : Integrable (fun w => differences known target (U w)) μ := by
    rw [hVfun]
    exact (integrable_const _).sub hsumint
  have hVmean : ∫ w, differences known target (U w) ∂μ = differences known target 0 := by
    rw [hVfun, integral_sub (integrable_const _) hsumint, integral_finsetSum _
      (fun i _ => (hint1 i).smul_const _)]
    simp [integral_smul_const, hmean]
  have hVm : Measurable (fun w => differences known target (U w)) := by
    rw [hVfun]
    exact measurable_const.sub (Finset.measurable_sum _
      (fun i _ => (hmeas i).smul_const _))
  have hcm : Measurable (fun w => ‖differences known target (U w)‖) := hVm.norm
  have hc2 : ∀ w, ‖differences known target (U w)‖ ^ 2 =
      ∑ a, known a ^ 2 + ∑ i, (target i - U w i) ^ 2 := fun w => hN (U w)
  have hiq : ∀ i, Integrable (fun w => (target i - U w i) ^ 2) μ := by
    intro i
    have e : (fun w => (target i - U w i) ^ 2) =
        fun w => (target i ^ 2 - 2 * target i * U w i) + (U w i) ^ 2 := by
      funext w; ring
    rw [e]
    exact ((integrable_const _).sub ((hint1 i).const_mul (2 * target i))).add (hint2 i)
  have hqv : ∀ i, ∫ w, (target i - U w i) ^ 2 ∂μ = target i ^ 2 + 1 / 3 := by
    intro i
    have e : (fun w => (target i - U w i) ^ 2) =
        fun w => (target i ^ 2 - 2 * target i * U w i) + (U w i) ^ 2 := by
      funext w; ring
    have i1 : Integrable (fun w => target i ^ 2 - 2 * target i * U w i) μ :=
      (integrable_const _).sub ((hint1 i).const_mul (2 * target i))
    rw [e, integral_add i1 (hint2 i),
      integral_sub (integrable_const (target i ^ 2)) ((hint1 i).const_mul (2 * target i)),
      integral_const_mul, hmean, hsq]
    simp
  have hsqint : Integrable (fun w => ‖differences known target (U w)‖ ^ 2) μ := by
    simp_rw [hc2]
    exact (integrable_const _).add (integrable_finsetSum _ (fun i _ => hiq i))
  have hsqval : ∫ w, ‖differences known target (U w)‖ ^ 2 ∂μ =
      ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [hc2]
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun i _ => hiq i)),
      integral_finsetSum _ (fun i _ => hiq i), hN 0]
    simp [hqv, Finset.sum_add_distrib]
    ring
  refine ⟨?_, ?_⟩
  · calc ‖differences known target 0‖ = ‖∫ w, differences known target (U w) ∂μ‖ := by
          rw [hVmean]
      _ ≤ ∫ w, ‖differences known target (U w)‖ ∂μ := norm_integral_le_integral_norm _
  · have hMem : MemLp (fun w => ‖differences known target (U w)‖) 2 μ :=
      (memLp_two_iff_integrable_sq hcm.aestronglyMeasurable).mpr hsqint
    have hvar := ProbabilityTheory.variance_nonneg (fun w => ‖differences known target (U w)‖) μ
    rw [ProbabilityTheory.variance_eq_sub hMem] at hvar
    have h2 : (∫ w, ‖differences known target (U w)‖ ∂μ) ^ 2 ≤
        ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
      rw [← hsqval]
      simpa [Pi.pow_apply] using hvar
    exact (le_abs_self _).trans (Real.abs_le_sqrt h2)
