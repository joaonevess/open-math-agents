import OMAStatements.S_mo_129290

theorem OMA.solution : type_of% @OMA.S_mo_129290.main := by
  intro V _ G _ hG D A M Q x y d deg first second
  have hA : ∀ z, A z y = if G.Adj y z then 1 else 0 := by
    intro z
    simp only [A, SimpleGraph.adjMatrix_apply]
    simp only [G.adj_comm z y]
  have hM : M x y = ∑ z, D x z * A z y := by simp [M, Matrix.mul_apply]
  have hQ : Q x y = ∑ z, (D x z) ^ 2 * A z y := by simp [Q, Matrix.mul_apply]
  have tri : ∀ z, G.Adj y z → G.dist x z ≤ G.dist x y + 1 ∧ G.dist x y ≤ G.dist x z + 1 := by
    intro z hz
    have h1 : G.dist y z = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz
    have h2 : G.dist z y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hz.symm
    refine ⟨?_, ?_⟩
    · have := hG.dist_triangle (u := x) (v := y) (w := z)
      omega
    · have := hG.dist_triangle (u := x) (v := z) (w := y)
      omega
  have hdef : ∀ z, D x z = (G.dist x z : ℤ) := fun z => rfl
  have hd : d = (G.dist x y : ℤ) := rfl
  have pt1 : ∀ z, ((D x z - d) ^ 2 + (D x z - d)) * A z y =
      2 * (if G.Adj y z ∧ (G.dist x z : ℤ) = (G.dist x y : ℤ) + 1 then 1 else 0) := by
    intro z
    rw [hA z, hdef, hd]
    by_cases hadj : G.Adj y z
    · obtain ⟨h1, h2⟩ := tri z hadj
      have : (G.dist x z : ℤ) = G.dist x y - 1 ∨ (G.dist x z : ℤ) = G.dist x y ∨
          (G.dist x z : ℤ) = G.dist x y + 1 := by omega
      rcases this with h | h | h
      · rw [h]; simp [hadj]; omega
      · rw [h]; simp [hadj]
      · rw [h]; simp [hadj]
    · simp [hadj]
  have pt2 : ∀ z, ((D x z - d) ^ 2 - (D x z - d)) * A z y =
      2 * (if G.Adj y z ∧ (G.dist x z : ℤ) = (G.dist x y : ℤ) + (-1) then 1 else 0) := by
    intro z
    rw [hA z, hdef, hd]
    by_cases hadj : G.Adj y z
    · obtain ⟨h1, h2⟩ := tri z hadj
      have : (G.dist x z : ℤ) = G.dist x y - 1 ∨ (G.dist x z : ℤ) = G.dist x y ∨
          (G.dist x z : ℤ) = G.dist x y + 1 := by omega
      rcases this with h | h | h
      · rw [h]; simp [hadj]; try omega
      · rw [h]; simp [hadj]
      · rw [h]; simp [hadj]; try omega
    · simp [hadj]
  have hfirst : first = ∑ z, (D x z - d) * A z y := by
    simp only [first, hM, deg, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hsecond : second = ∑ z, (D x z - d) ^ 2 * A z y := by
    simp only [second, hM, hQ, deg, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e1 : second + first = ∑ z, ((D x z - d) ^ 2 + (D x z - d)) * A z y := by
    rw [hsecond, hfirst, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  have e2 : second - first = ∑ z, ((D x z - d) ^ 2 - (D x z - d)) * A z y := by
    rw [hsecond, hfirst, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  refine ⟨?_, ?_⟩
  · rw [e1, OMA.S_mo_129290.neighborCounts, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun z _ => pt1 z).symm
  · rw [e2, OMA.S_mo_129290.neighborCounts, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun z _ => pt2 z).symm
