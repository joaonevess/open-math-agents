import OMAStatements.S_mo_83941

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro α _ P _ π _ f g A hf hg ⟨Cf, hCf0, hCf⟩ ⟨Cg, hCg0, hCg⟩ hA
  set μ : Measure (α × α) := Measure.compProd π P with hμ
  have hf1 : Measurable (fun z : α × α => f z.1) := hf.comp measurable_fst
  have hf2 : Measurable (fun z : α × α => f z.2) := hf.comp measurable_snd
  have hg1 : Measurable (fun z : α × α => g z.1) := hg.comp measurable_fst
  have hg2 : Measurable (fun z : α × α => g z.2) := hg.comp measurable_snd
  have ha : Measurable (fun z : α × α => f z.2 - f z.1) := hf2.sub hf1
  have hab : ∀ z : α × α, |f z.2 - f z.1| ≤ 2 * Cf := fun z =>
    (abs_sub _ _).trans (by linarith [hCf z.1, hCf z.2])
  have hint : ∀ (φ : α × α → ℝ) (C : ℝ), Measurable φ → (∀ z, |φ z| ≤ C) →
      ∀ S : Set (α × α), IntegrableOn φ S μ := by
    intro φ C hφ hb S
    exact Integrable.of_bound hφ.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa using hb z)
  have hI1 : ∀ S : Set (α × α), IntegrableOn (fun z : α × α => (f z.2 - f z.1) * g z.1) S μ := by
    refine hint _ (2 * Cf * Cg) (ha.mul hg1) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hab z) (hCg z.1) (abs_nonneg _) (by positivity)
  have hI2 : ∀ S : Set (α × α), IntegrableOn (fun z : α × α => (f z.2 - f z.1) * g z.2) S μ := by
    refine hint _ (2 * Cf * Cg) (ha.mul hg2) fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (hab z) (hCg z.2) (abs_nonneg _) (by positivity)
  -- left-hand side as an integral over A × univ
  have hL : ∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π =
      ∫ z in A ×ˢ (Set.univ : Set α), (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [hμ, Measure.setIntegral_compProd hA MeasurableSet.univ (hI1 _)]
    refine setIntegral_congr_fun hA fun x _ => ?_
    simp only [OMA.S_mo_83941.Delta, Measure.restrict_univ]
    rw [← integral_mul_const]
  have hsplit : A ×ˢ (Set.univ : Set α) = A ×ˢ A ∪ A ×ˢ Aᶜ := by
    rw [← Set.prod_union, Set.union_compl_self]
  have hdisj : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h2⟩ ⟨_, h3⟩
    exact h3 h2
  have hU : ∫ z in A ×ˢ (Set.univ : Set α), (f z.2 - f z.1) * g z.1 ∂μ =
      ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ + ∫ z in A ×ˢ Aᶜ, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [hsplit]
    exact setIntegral_union hdisj (hA.prod hA.compl) (hI1 _) (hI1 _)
  -- the swapped term
  have hS : ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂(μ.map Prod.swap) =
      -∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [Measure.restrict_map measurable_swap (hA.prod hA), Set.preimage_swap_prod,
      integral_map measurable_swap.aemeasurable
        (show Measurable (fun z : α × α => (f z.2 - f z.1) * g z.2) from ha.mul hg2).aestronglyMeasurable,
      ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hD : ∫ z in A ×ˢ A, (f z.2 - f z.1) * (g z.2 - g z.1) ∂μ =
      ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.2 ∂μ - ∫ z in A ×ˢ A, (f z.2 - f z.1) * g z.1 ∂μ := by
    rw [← integral_sub (hI2 _) (hI1 _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    ring
  rw [hL, hU, hD, hS]
  ring
