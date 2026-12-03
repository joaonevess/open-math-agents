import OMAStatements.S_mo_172409

namespace ZetaAux

open Set MeasureTheory

lemma hull_eq_iff {V : Type*} (loc : V → EuclideanSpace ℝ (Fin 2))
    (hinj : Function.Injective loc) (S : Finset V) (C : Set V) :
    convexHull ℝ (loc '' C) = convexHull ℝ (loc '' (S : Set V)) ↔
      ∀ i, (loc i ∈ (convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ → i ∈ C) ∧
           (loc i ∉ convexHull ℝ (loc '' (S : Set V)) → i ∉ C) := by
  have hHfin : (loc '' (S : Set V)).Finite := S.finite_toSet.image _
  have hHc : IsCompact (convexHull ℝ (loc '' (S : Set V))) := hHfin.isCompact_convexHull ℝ
  have hext_fin : ((convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ).Finite :=
    hHfin.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have hKM : convexHull ℝ ((convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ) =
      convexHull ℝ (loc '' (S : Set V)) := by
    have h1 := closure_convexHull_extremePoints hHc (convex_convexHull ℝ (loc '' (S : Set V)))
    rwa [(hext_fin.isCompact_convexHull ℝ).isClosed.closure_eq] at h1
  constructor
  · intro h i
    constructor
    · intro hi
      have : loc i ∈ loc '' C := by
        have h2 : loc i ∈ (convexHull ℝ (loc '' C)).extremePoints ℝ := by rw [h]; exact hi
        exact extremePoints_convexHull_subset (𝕜 := ℝ) h2
      obtain ⟨j, hj, hji⟩ := this
      rwa [← hinj hji]
    · intro hi hiC
      exact hi (h ▸ subset_convexHull ℝ _ (mem_image_of_mem loc hiC))
  · intro h
    apply Subset.antisymm
    · apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨j, hj, rfl⟩
      by_contra hn
      exact (h j).2 hn hj
    · calc convexHull ℝ (loc '' (S : Set V))
          = convexHull ℝ ((convexHull ℝ (loc '' (S : Set V))).extremePoints ℝ) := hKM.symm
        _ ⊆ convexHull ℝ (loc '' C) := by
          apply convexHull_mono
          intro x hx
          obtain ⟨i, hi, rfl⟩ := extremePoints_convexHull_subset (𝕜 := ℝ) hx
          exact ⟨i, (h i).1 hx, rfl⟩

end ZetaAux

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_172409.main := by
  intro V Ω _ _ loc hinj μ _ draw p hmeas hind hp S H
  classical
  have hH : H = convexHull ℝ (loc '' (S : Set V)) := rfl
  clear_value H
  let T : V → Set Bool := fun i =>
    if loc i ∈ H.extremePoints ℝ then {true} else if loc i ∉ H then {false} else univ
  have hE : {ω | OMA.S_mo_172409.sampleHull loc draw ω = H} = ⋂ i, draw i ⁻¹' T i := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    unfold OMA.S_mo_172409.sampleHull
    rw [hH, ZetaAux.hull_eq_iff loc hinj S, ← hH]
    refine forall_congr' fun i => ?_
    have hsub : loc i ∈ H.extremePoints ℝ → loc i ∈ H := fun h => h.1
    by_cases h1 : loc i ∈ H.extremePoints ℝ
    · have h1' : (loc i ∈ H) := hsub h1
      simp only [T, if_pos h1]
      cases hd : draw i ω <;> simp [mem_ofPred_eq, hd, h1, h1']
    · by_cases h2 : loc i ∈ H
      · simp only [T, if_neg h1, h2, not_true_eq_false, if_false]
        simp [h1]
      · simp only [T, if_neg h1, if_pos h2]
        cases hd : draw i ω <;> simp [mem_ofPred_eq, hd, h1, h2]
  have hprod : μ (⋂ i, draw i ⁻¹' T i) = ∏ i, μ (draw i ⁻¹' T i) :=
    hind.meas_iInter (fun i => ⟨T i, MeasurableSet.of_discrete, rfl⟩)
  rw [measureReal_def, hE, hprod, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hc : draw i ⁻¹' {false} = (draw i ⁻¹' {true})ᶜ := by
    ext ω
    cases hd : draw i ω <;> simp [hd]
  have hm : MeasurableSet (draw i ⁻¹' {true}) := hmeas i (MeasurableSet.of_discrete)
  by_cases h1 : loc i ∈ H.extremePoints ℝ
  · have hT : T i = {true} := by simp only [T, if_pos h1]
    rw [hT, if_pos h1]
    exact hp i
  · by_cases h2 : loc i ∈ H
    · have hT : T i = univ := by simp only [T, if_neg h1, if_neg (not_not.mpr h2)]
      rw [hT, preimage_univ, measure_univ, ENNReal.toReal_one, if_neg h1,
        if_neg (not_not.mpr h2)]
    · have hT : T i = {false} := by simp only [T, if_neg h1, if_pos h2]
      rw [hT, hc, if_neg h1, if_pos h2, ← measureReal_def, measureReal_compl hm, probReal_univ, hp i]
