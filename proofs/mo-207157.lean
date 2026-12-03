import OMAStatements.S_mo_207157

namespace ZetaAux

open OMA.S_mo_207157

lemma vm_eq {n : ℕ} (s : Finset (E n)) :
    vertexMixtures s = convexHull ℝ (s : Set (E n)) := by
  rw [Finset.convexHull_eq]
  ext y
  constructor
  · rintro ⟨w, h0, h1, h2⟩
    exact ⟨w, h0, h1, by rw [Finset.centerMass_eq_of_sum_1 _ _ h1]; simpa using h2⟩
  · rintro ⟨w, h0, h1, h2⟩
    exact ⟨w, h0, h1, by
      rw [Finset.centerMass_eq_of_sum_1 _ _ h1] at h2; simpa using h2⟩

lemma part1 (n : ℕ) (s : Finset (E n)) (hs : s.Nonempty) (x : E n) :
    fromVertices s x ≤ 1 ↔ x ∈ convexHull ℝ (s : Set (E n)) := by
  have hne : (convexHull ℝ (s : Set (E n))).Nonempty :=
    convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hs)
  have hcl : IsClosed (convexHull ℝ (s : Set (E n))) :=
    (s.finite_toSet.isCompact_convexHull ℝ).isClosed
  have key := Metric.mem_closure_iff_infDist_zero (x := x) hne
  rw [hcl.closure_eq] at key
  unfold fromVertices
  rw [vm_eq]
  have hnn := Metric.infDist_nonneg (x := x) (s := convexHull ℝ (s : Set (E n)))
  constructor
  · intro h
    exact key.2 (by linarith)
  · intro hx
    rw [key.1 hx]
    simp

lemma part2 (n m : ℕ) (a : Fin m → E n →ₗ[ℝ] ℝ) (b : Fin m → ℝ) (x : E n) :
    fromHalfspaces a b x ≤ 1 ↔ ∀ i : Fin m, a i x ≤ b i := by
  unfold fromHalfspaces
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin m)), 0 ≤ max 0 (a i x - b i) :=
    fun i _ => le_max_left _ _
  constructor
  · intro h i
    have hsum : ∑ i : Fin m, max 0 (a i x - b i) ≤ 0 := by linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
      (le_antisymm hsum (Finset.sum_nonneg hnn)) i (Finset.mem_univ _)
    have h2 : a i x - b i ≤ 0 := le_trans (le_max_right _ _) h0.le
    linarith
  · intro h
    have : ∑ i : Fin m, max 0 (a i x - b i) = 0 :=
      Finset.sum_eq_zero (fun i _ => max_eq_left (sub_nonpos.2 (h i)))
    linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_207157.main := by
  refine ⟨fun n s hs x => ZetaAux.part1 n s hs x, fun n m a b x => ZetaAux.part2 n m a b x⟩
