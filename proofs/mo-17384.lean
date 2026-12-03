import OMAStatements.S_mo_17384

namespace ZetaAux
open OMA.S_mo_17384

lemma single_mem (n : ℕ) (j : Fin n) (c : ℝ) (hc : |c| ≤ 1) :
    (Pi.single j c : Fin n → ℝ) ∈ unitL1Ball n := by
  unfold unitL1Ball
  simp only [Set.mem_setOf_eq]
  rw [Finset.sum_eq_single j]
  · simpa using hc
  · intro i _ hi
    simp [Pi.single_apply, hi]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma ball_convex (n : ℕ) : Convex ℝ (unitL1Ball n) := by
  intro x hx y hy a b ha hb hab
  simp only [unitL1Ball, Set.mem_setOf_eq] at *
  calc ∑ i, |(a • x + b • y) i| ≤ ∑ i, (a * |x i| + b * |y i|) := by
        apply Finset.sum_le_sum
        intro i _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * ∑ i, |x i| + b * ∑ i, |y i| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by linarith

end ZetaAux

open OMA.S_mo_17384 ZetaAux in
theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  intro m n A
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ∑ i, |x i| ≤ 1 := hx
    have hc := convex_convexHull ℝ (signedColumns A)
    let w : Option (Fin n) → ℝ := fun o => match o with
      | none => 1 - ∑ i, |x i|
      | some i => |x i|
    let z : Option (Fin n) → (Fin m → ℝ) := fun o => match o with
      | none => 0
      | some i => if 0 ≤ x i then (fun r => A r i) else (fun r => - A r i)
    have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w o := by
      intro o _
      cases o with
      | none => simp only [w]; linarith
      | some i => exact abs_nonneg _
    have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin n))), w o = 1 := by
      rw [Fintype.sum_option]
      simp only [w]
      ring
    have hz : ∀ o ∈ (Finset.univ : Finset (Option (Fin n))),
        z o ∈ convexHull ℝ (signedColumns A) := by
      intro o _
      apply subset_convexHull
      cases o with
      | none => exact Set.mem_insert _ _
      | some i =>
        apply Set.mem_insert_of_mem
        simp only [z]
        split_ifs
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
    have key := hc.sum_mem hw0 hw1 hz
    convert key using 1
    rw [Fintype.sum_option]
    ext r
    simp only [w, z, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_apply,
      Pi.zero_apply, mul_zero, zero_add, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ x i
    · simp [h, abs_of_nonneg h]
      ring
    · have h' : x i < 0 := not_le.mp h
      simp [h, abs_of_neg h']
      ring
  · apply convexHull_min
    · intro y hy
      rcases hy with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨0, by simp [unitL1Ball], by simp⟩
      · refine ⟨Pi.single j 1, single_mem n j 1 (by simp), ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      · refine ⟨Pi.single j (-1), single_mem n j (-1) (by simp), ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    · exact (ball_convex n).linear_image (Matrix.mulVecLin A)

