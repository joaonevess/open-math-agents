import OMAStatements.S_mo_260424

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  refine ⟨!![((Real.sqrt 2 : ℝ) : ℂ), ((Real.sqrt 2 : ℝ) : ℂ); 0, 0], !![1, 1; 1, 1], ?_, ?_, 0, ?_⟩
  · have : (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℂ) = (!![1, 1; 0, 0])ᴴ * (!![1, 1; 0, 0]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h2] <;> norm_num
  · simp
    have : (1:ℝ) < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa [abs_of_nonneg (Real.sqrt_nonneg 2)] using this
