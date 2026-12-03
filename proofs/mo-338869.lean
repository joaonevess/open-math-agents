import OMAStatements.S_mo_338869

namespace Aux338869
open Matrix

lemma root_prop (p q : ℝ) (h : p * q = -1/2) (z : ℂ)
    (hz : Polynomial.eval z
      (((!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)).charpoly) = 0) :
    z.im ≠ 0 ∧ ‖z‖ < 1 := by
  rw [Matrix.charpoly_fin_two] at hz
  have hpq : (p : ℂ) * q = -1/2 := by exact_mod_cast h
  have hz2 : z ^ 2 = -(1/2 : ℂ) := by
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at hz
    linear_combination hz + hpq
  constructor
  · intro him
    have hre := congrArg Complex.re hz2
    simp [sq, him] at hre
    nlinarith [sq_nonneg z.re]
  · have hn : ‖z‖ ^ 2 = 1/2 := by
      rw [← norm_pow, hz2]; norm_num
    nlinarith [norm_nonneg z]

lemma diverge (x : Fin 2 → ℝ) (hx : x 0 ≠ 0) :
    Filter.Tendsto (fun n : ℕ => |Matrix.mulVec
      ((!![0, 3; -1/6, 0] * !![0, 1/6; -3, 0] : Matrix (Fin 2) (Fin 2) ℝ) ^ n) x 0|)
      Filter.atTop Filter.atTop := by
  have hAB : (!![0, 3; -1/6, 0] * !![0, 1/6; -3, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = Matrix.diagonal ![(-9:ℝ), -1/36] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [hAB]
  have h1 : ∀ n : ℕ, |Matrix.mulVec ((Matrix.diagonal ![(-9:ℝ), -1/36]) ^ n) x 0| = 9 ^ n * |x 0| := by
    intro n
    rw [Matrix.diagonal_pow, Matrix.mulVec_diagonal]
    simp [abs_mul, abs_pow]
  simp_rw [h1]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 9)).atTop_mul_const
    (abs_pos.mpr hx)

end Aux338869

theorem OMA.solution : type_of% @OMA.S_mo_338869.main := by
  refine ⟨!![0, 3; -1/6, 0], !![0, 1/6; -3, 0], ?_, ?_, ?_⟩
  · intro z hz
    exact Aux338869.root_prop 3 (-1/6) (by norm_num) z hz
  · intro z hz
    exact Aux338869.root_prop (1/6) (-3) (by norm_num) z hz
  · intro x hx
    exact Aux338869.diverge x hx
