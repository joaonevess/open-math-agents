import OMAStatements.S_mo_130128

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_130128.main := by
  refine ⟨!![1, 3/10, 3/10; 3/10, 1, -3/10; 3/10, -3/10, 1], ?_, ?_, ?_⟩
  · apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · intro x hx
      have hx' : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        by_contra hcon
        apply hx
        have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
        funext i
        fin_cases i <;> simp [h0, h1, h2]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 - x 2)]
  · intro i
    fin_cases i <;> simp
  · rintro ⟨r, hr, M, d, h⟩
    interval_cases r
    · have := congrFun (congrFun h 0) 1
      simp [Matrix.diagonal] at this
    · have h01 := congrFun (congrFun h 0) 1
      have h02 := congrFun (congrFun h 0) 2
      have h12 := congrFun (congrFun h 1) 2
      simp [Matrix.mul_apply, Matrix.diagonal] at h01 h02 h12
      have e : (M 0 0 * M 1 0) * (M 0 0 * M 2 0) * (M 1 0 * M 2 0) = (M 0 0 * M 1 0 * M 2 0) ^ 2 := by
        ring
      rw [← h01, ← h02, ← h12] at e
      nlinarith [sq_nonneg (M 0 0 * M 1 0 * M 2 0)]
