import OMAStatements.S_mo_209824

namespace ZetaAux

open MeasureTheory OMA.S_mo_209824

theorem basis_addHaar : (Pi.basisFun ℝ (Fin 2)).addHaar = volume := by
  rw [Module.Basis.addHaar_def, Module.Basis.parallelepiped_basisFun, addHaarMeasure_eq_volume_pi]

theorem area_par (v a b : ℤ × ℤ) :
    area (latticeParallelogram v a b) = |(a.1 : ℝ) * b.2 - a.2 * b.1| := by
  have hP : latticeParallelogram v a b =
      (fun p => p + (-(latticePt v))) ⁻¹' parallelepiped ![latticePt a, latticePt b] := by
    ext p
    simp only [latticeParallelogram, Set.mem_setOf_eq, Set.mem_preimage, mem_parallelepiped_iff,
      Fin.sum_univ_two]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨![s, t], ?_, ?_⟩
      · constructor
        · intro i; fin_cases i <;> simp [hs.1, ht.1]
        · intro i; fin_cases i <;> simp [hs.2, ht.2]
      · simp; abel
    · rintro ⟨w, hw, h⟩
      refine ⟨w 0, ⟨hw.1 0, hw.2 0⟩, w 1, ⟨hw.1 1, hw.2 1⟩, ?_⟩
      simp at h
      rw [add_assoc, ← h]; abel
  unfold area
  rw [hP, ← basis_addHaar, measure_preimage_add_right, Measure.addHaar_parallelepiped]
  rw [ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, latticePt]
  ring_nf


def Tset : Set (Fin 2 → ℝ) := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

theorem vol_T : volume Tset = ENNReal.ofReal (1 / 2) := by
  let T' : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have hT' : MeasurableSet T' := by
    apply MeasurableSet.inter
    · exact measurableSet_le measurable_const measurable_fst
    · apply MeasurableSet.inter
      · exact measurableSet_le measurable_const measurable_snd
      · exact measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have h1 : Tset = (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹' T' := by
    ext p
    simp [Tset, T', MeasurableEquiv.finTwoArrow]
  rw [h1, (volume_preserving_finTwoArrow ℝ).measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply hT']
  have h2 : (fun x : ℝ => volume (Prod.mk x ⁻¹' T')) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ENNReal.ofReal (1 - x)) := by
    funext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' T' = Set.Icc 0 (1 - x) := by
        ext y
        simp only [T', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
        constructor
        · rintro ⟨_, h0, h2⟩; exact ⟨h0, by linarith⟩
        · rintro ⟨h0, h2⟩; exact ⟨hx.1, h0, by linarith⟩
      rw [this, Real.volume_Icc]; simp
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' T' = ∅ := by
        ext y
        simp only [T', Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h0, h1, h2⟩
        exact hx ⟨h0, by linarith⟩
      rw [this]; simp
  rw [h2, lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
    simp
    norm_num
  · exact (continuous_const.sub continuous_id).integrableOn_Icc
  · exact (ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun x hx => by simp; linarith [hx.2])


theorem convexT : Convex ℝ Tset := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

theorem interior_ne (F : Set (Fin 2 → ℝ))
    (hF : F = convexHull ℝ (latticePt '' (({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))) :
    (interior F).Nonempty := by
  have hconv : Convex ℝ F := hF ▸ convex_convexHull ℝ _
  have hq : ∀ i : Fin 3, ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)] i ∈ F := by
    intro i
    rw [hF]
    fin_cases i <;> exact subset_convexHull ℝ _ ⟨_, by simp, rfl⟩
  let U : Set (Fin 2 → ℝ) := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hU : IsOpen U := by
    apply IsOpen.inter
    · exact isOpen_lt continuous_const (continuous_apply 0)
    · apply IsOpen.inter
      · exact isOpen_lt continuous_const (continuous_apply 1)
      · exact isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const
  have hUF : U ⊆ F := by
    rintro p ⟨h0, h1, h2⟩
    have := hconv.sum_mem (t := Finset.univ) (w := ![1 - p 0 - p 1, p 0, p 1])
      (z := ![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)])
      (by
        intro i _
        fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => hq i)
    convert this using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, latticePt]
  refine ⟨![1 / 4, 1 / 4], interior_maximal hUF hU ?_⟩
  simp only [U, Set.mem_setOf_eq]
  norm_num

end ZetaAux

open MeasureTheory OMA.S_mo_209824 ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α h
  set S : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)} with hS
  set F : Set (Fin 2 → ℝ) := convexHull ℝ (latticePt '' (S : Set (ℤ × ℤ))) with hF
  have hint : (interior F).Nonempty := ZetaAux.interior_ne F hF
  obtain ⟨v, a, b, hsub, harea⟩ := h F ⟨S, hF, hint⟩
  have hFT : F ⊆ ZetaAux.Tset := by
    apply convexHull_min _ ZetaAux.convexT
    rintro _ ⟨z, hz, rfl⟩
    simp only [hS, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [ZetaAux.Tset, latticePt]
  have hFarea : area F ≤ 1 / 2 := by
    unfold area
    have h1 : volume F ≤ volume ZetaAux.Tset := measure_mono hFT
    rw [ZetaAux.vol_T] at h1
    have := ENNReal.toReal_mono (by simp) h1
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  have hFnn : 0 ≤ area F := ENNReal.toReal_nonneg
  have hmem : ∀ z : ℤ × ℤ, z ∈ S → ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      latticePt z = latticePt v + s • latticePt a + t • latticePt b := by
    intro z hz
    exact hsub (subset_convexHull ℝ _ ⟨z, hz, rfl⟩)
  obtain ⟨s0, -, t0, -, e0⟩ := hmem (0, 0) (by simp [hS])
  obtain ⟨s1, -, t1, -, e1⟩ := hmem (1, 0) (by simp [hS])
  obtain ⟨s2, -, t2, -, e2⟩ := hmem (0, 1) (by simp [hS])
  have c0 := congrFun e0 0
  have c0' := congrFun e0 1
  have c1 := congrFun e1 0
  have c1' := congrFun e1 1
  have c2 := congrFun e2 0
  have c2' := congrFun e2 1
  simp [latticePt] at c0 c0' c1 c1' c2 c2'
  have hdet : ((a.1 : ℝ) * b.2 - a.2 * b.1) * ((s1 - s0) * (t2 - t0) - (s2 - s0) * (t1 - t0)) = 1 := by
    linear_combination (-(a.2 * (s2 - s0) + b.2 * (t2 - t0))) * (c1 - c0) - (c2' - c0') +
      (a.1 * (s2 - s0) + b.1 * (t2 - t0)) * (c1' - c0')
  have hne : ((a.1 : ℝ) * b.2 - a.2 * b.1) ≠ 0 := by
    intro h0; rw [h0] at hdet; simp at hdet
  have hz : (a.1 * b.2 - a.2 * b.1 : ℤ) ≠ 0 := by
    intro h0
    apply hne
    exact_mod_cast h0
  have h1 : (1 : ℝ) ≤ |(a.1 : ℝ) * b.2 - a.2 * b.1| := by
    have : (1 : ℤ) ≤ |a.1 * b.2 - a.2 * b.1| := Int.one_le_abs hz
    exact_mod_cast this
  rw [ZetaAux.area_par] at harea
  have hApos : 0 < area F := by
    rcases hFnn.eq_or_lt with h0 | h0
    · rw [← h0] at harea; linarith
    · exact h0
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_mul_of_pos_right hlt hApos
  linarith
