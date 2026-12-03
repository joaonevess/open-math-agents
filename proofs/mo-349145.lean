import OMAStatements.S_mo_349145

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_349145.main := by
  refine ⟨?_, ?_⟩
  · intro n G _
    have hw : ∀ i, OMA.S_mo_349145.weight G i ^ 2 = (G.degree i : ℝ) := fun i =>
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hwpos : ∀ i, G.degree i ≠ 0 → OMA.S_mo_349145.weight G i ≠ 0 := by
      intro i hi
      unfold OMA.S_mo_349145.weight
      exact (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hi)).ne'
    have hdeg : ∀ i j, G.Adj i j → G.degree i ≠ 0 := by
      intro i j h
      exact (G.degree_pos_iff_exists_adj i |>.2 ⟨j, h⟩).ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.transpose_apply, OMA.S_mo_349145.normalized, Matrix.of_apply]
      simp [G.adj_comm, mul_comm]
    · intro i
      unfold OMA.S_mo_349145.scale
      split_ifs with h
      · exact one_ne_zero
      · exact hwpos i h
    · ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [OMA.S_mo_349145.normalized, OMA.S_mo_349145.walk, Matrix.of_apply]
      by_cases h : G.Adj i j
      · simp only [h, if_true]
        have hi := hdeg i j h
        have hj := hdeg j i h.symm
        have si : OMA.S_mo_349145.scale G i = OMA.S_mo_349145.weight G i := if_neg hi
        have sj : OMA.S_mo_349145.scale G j = OMA.S_mo_349145.weight G j := if_neg hj
        have wi := hwpos i hi
        have wj := hwpos j hj
        rw [si, sj, ← hw i]
        field_simp
      · simp [h]
    · ext i
      simp only [Matrix.mulVec, dotProduct, OMA.S_mo_349145.normalized, Matrix.of_apply]
      have hterm : ∀ j, (if G.Adj i j then (OMA.S_mo_349145.weight G i *
          OMA.S_mo_349145.weight G j)⁻¹ else 0) * OMA.S_mo_349145.weight G j =
          if G.Adj i j then (OMA.S_mo_349145.weight G i)⁻¹ else 0 := by
        intro j
        by_cases h : G.Adj i j
        · have wj := hwpos j (hdeg j i h.symm)
          have wi := hwpos i (hdeg i j h)
          simp only [h, if_true]
          field_simp
        · simp [h]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : (Finset.univ.filter (G.Adj i)).card = G.degree i := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      rw [hc]
      by_cases hi : G.degree i = 0
      · have : OMA.S_mo_349145.weight G i = 0 := by
          unfold OMA.S_mo_349145.weight; simp [hi]
        simp [hi, this]
      · have wi := hwpos i hi
        rw [← hw i]
        field_simp
  · have hd0 : (SimpleGraph.starGraph (0 : Fin 5)).degree 0 = 4 := by decide
    have hd1 : ∀ j : Fin 5, j ≠ 0 → (SimpleGraph.starGraph (0 : Fin 5)).degree j = 1 := by decide
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [Fin.sum_univ_five]
    simp [OMA.S_mo_349145.normalized, OMA.S_mo_349145.weight, hd0, hd1, SimpleGraph.starGraph_adj, hs4]
    norm_num
