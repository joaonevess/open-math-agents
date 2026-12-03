import OMAStatements.S_mo_76324

namespace ZetaAux

open MeasureTheory OMA.S_mo_76324

lemma refl_meas (c : ℝ × ℝ) : Measurable (reflection c) := by
  unfold reflection
  fun_prop

lemma refl_cont (c : ℝ × ℝ) : Continuous (reflection c) := by
  unfold reflection
  fun_prop

lemma refl_refl (c x : ℝ × ℝ) : reflection c (reflection c x) = x := by
  unfold reflection
  ext <;> simp

lemma g_refl (c x p q : ℝ × ℝ) :
    (squaredDistance (reflection c x) p - squaredDistance (reflection c x) q) +
      (squaredDistance x p - squaredDistance x q) =
      2 * (squaredDistance c p - squaredDistance c q) := by
  unfold squaredDistance reflection
  ring

lemma cont_sd (p : ℝ × ℝ) : Continuous (fun x : ℝ × ℝ => squaredDistance x p) := by
  unfold squaredDistance
  fun_prop

lemma half_le (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (c : ℝ × ℝ)
    (hμ : μ.map (reflection c) = μ) (p q : ℝ × ℝ) (h : squaredDistance c p ≤ squaredDistance c q) :
    (1 / 2 : ENNReal) ≤ μ {x | squaredDistance x p ≤ squaredDistance x q} := by
  set H : Set (ℝ × ℝ) := {x | squaredDistance x p ≤ squaredDistance x q} with hH
  have hHm : MeasurableSet H :=
    (isClosed_le (cont_sd p) (cont_sd q)).measurableSet
  have h1 : μ H = μ (reflection c ⁻¹' H) := by
    conv_lhs => rw [← hμ]
    exact Measure.map_apply (refl_meas c) hHm
  have hcov : (Set.univ : Set (ℝ × ℝ)) ⊆ H ∪ reflection c ⁻¹' H := by
    intro x _
    by_cases hx : x ∈ H
    · exact Or.inl hx
    · right
      have := g_refl c x p q
      simp only [hH, Set.mem_setOf_eq, Set.mem_preimage] at hx ⊢
      linarith
  have h2 : (1 : ENNReal) ≤ μ H * 2 := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (H ∪ reflection c ⁻¹' H) := measure_mono hcov
      _ ≤ μ H + μ (reflection c ⁻¹' H) := measure_union_le _ _
      _ = μ H * 2 := by rw [← h1]; ring
  exact ENNReal.div_le_of_le_mul h2

lemma half_lt (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] (c : ℝ × ℝ)
    (hμ : μ.map (reflection c) = μ) (p q : ℝ × ℝ) (h : squaredDistance c p < squaredDistance c q) :
    (1 / 2 : ENNReal) < μ {x | squaredDistance x p < squaredDistance x q} := by
  set O : Set (ℝ × ℝ) := {x | squaredDistance x p < squaredDistance x q} with hO
  have hOo : IsOpen O := isOpen_lt (cont_sd p) (cont_sd q)
  have hOm : MeasurableSet O := hOo.measurableSet
  have hrOo : IsOpen (reflection c ⁻¹' O) := hOo.preimage (refl_cont c)
  have h1 : μ O = μ (reflection c ⁻¹' O) := by
    conv_lhs => rw [← hμ]
    exact Measure.map_apply (refl_meas c) hOm
  have hcov : O ∪ reflection c ⁻¹' O = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ O
    · exact Or.inl hx
    · right
      have := g_refl c x p q
      simp only [hO, Set.mem_setOf_eq, Set.mem_preimage, not_lt] at hx ⊢
      linarith
  have hc : c ∈ O ∩ reflection c ⁻¹' O := by
    have hrc : reflection c c = c := by
      unfold reflection; ext <;> simp <;> ring
    refine ⟨h, ?_⟩
    simp only [Set.mem_preimage, hrc]
    exact h
  have hpos : 0 < μ (O ∩ reflection c ⁻¹' O) :=
    (hOo.inter hrOo).measure_pos μ ⟨c, hc⟩
  have hu := measure_union_add_inter (μ := μ) O (hrOo.measurableSet)
  rw [hcov, measure_univ, ← h1] at hu
  have h2 : (1 : ENNReal) < μ O * 2 := by
    have : μ O * 2 = 1 + μ (O ∩ reflection c ⁻¹' O) := by rw [hu]; ring
    rw [this]
    exact ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne'
  exact ENNReal.div_lt_of_lt_mul h2

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_76324.main := by
  intro μ _ _ c a hμ
  constructor
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
      (fun i => OMA.S_mo_76324.squaredDistance c (a i)) ⟨0, Finset.mem_univ _⟩
    exact ⟨i, fun j => ZetaAux.half_le μ c hμ _ _ (hi j (Finset.mem_univ _))⟩
  · intro i hi j hj
    exact ZetaAux.half_lt μ c hμ _ _ (hi j hj)
