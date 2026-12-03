import OMAStatements.S_mo_285932

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_285932.main := by
  intro Ω _ P _ n k _ hk hkn X Y hXm hYm hX01 hY01 hXP hYP hind
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hE : ∀ (f : Ω → ℝ), Measurable f → (∀ ω, f ω = 0 ∨ f ω = 1) →
      P (f ⁻¹' {1}) = ENNReal.ofReal (1 / k) → ∫ ω, f ω ∂P = 1 / k := by
    intro f hf h01 hP
    have e : (fun ω => f ω) = (f ⁻¹' {1}).indicator (fun _ => (1:ℝ)) := by
      funext ω
      by_cases h : f ω = 1
      · simp [Set.indicator, h]
      · have h0 := (h01 ω).resolve_right h
        simp [Set.indicator, h0]
    rw [e, integral_indicator_const _ (hf (measurableSet_singleton 1))]
    simp [Measure.real, hP]
  have hXE : ∀ i, ∫ ω, X i ω ∂P = 1 / k := fun i => hE (X i) (hXm i) (hX01 i) (hXP i)
  have hYE : ∀ i, ∫ ω, Y i ω ∂P = 1 / k := fun i => hE (Y i) (hYm i) (hY01 i) (hYP i)
  have hint : ∀ f : Ω → ℝ, Measurable f → (∀ ω, f ω = 0 ∨ f ω = 1) → Integrable f P := by
    intro f hf h01
    refine Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
    rcases h01 ω with h | h <;> simp [h]
  have hprod : ∀ i j, ∫ ω, X i ω * Y j ω ∂P = 1 / k * (1 / k) := by
    intro i j
    have hi : IndepFun (X i) (Y j) P :=
      hind.indepFun (i := Sum.inl i) (j := Sum.inr j) (by simp)
    have := hi.integral_mul_eq_mul_integral (hXm i).aestronglyMeasurable (hYm j).aestronglyMeasurable
    simpa [hXE, hYE] using this
  have hprodint : ∀ i j, Integrable (fun ω => X i ω * Y j ω) P := by
    intro i j
    refine Integrable.of_bound ((hXm i).mul (hYm j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => ?_)
    rcases hX01 i ω with h | h <;> rcases hY01 j ω with h' | h' <;> simp [h, h']
  have e1 : (fun ω => ∑ i : ZMod n, X i ω * ∑ j ∈ Finset.range k, Y (i + (j : ZMod n)) ω) =
      fun ω => ∑ i : ZMod n, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω := by
    funext ω
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [e1, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hprodint _ _))]
  have e2 : ∀ i : ZMod n, ∫ ω, ∑ j ∈ Finset.range k, X i ω * Y (i + (j : ZMod n)) ω ∂P
      = ∑ j ∈ Finset.range k, 1 / (k:ℝ) * (1 / k) := by
    intro i
    rw [integral_finsetSum _ (fun j _ => hprodint _ _)]
    exact Finset.sum_congr rfl fun j _ => hprod _ _
  simp only [e2]
  simp
  field_simp
