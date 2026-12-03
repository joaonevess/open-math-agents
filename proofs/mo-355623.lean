import OMAStatements.S_mo_355623

namespace ZetaAux

open OMA.S_mo_355623

theorem key : ∀ (f p k : ℝ), 0 < p → f ≠ 0 →
      (1 / f ^ 2) * (‖detNum f p k‖ / ‖detDen f p‖) = 1 := by
  intro f p k hp hf
  have hstar : star (omega f p) = ((f * p : ℝ) : ℂ) / 2 - Complex.I * (((Real.sqrt p : ℝ) : ℂ) / 2) := by
    simp [omega, Complex.star_def]
    ring
  have hN : detNum f p k = (f : ℂ) ^ 3 * (Complex.I * (Real.sqrt p : ℂ)) := by
    simp only [detNum, Matrix.det_fin_two_of, hstar]
    simp only [omega]
    ring
  have hD : detDen f p = (f : ℂ) * (Complex.I * (Real.sqrt p : ℂ)) := by
    simp only [detDen, Matrix.det_fin_two_of, hstar]
    simp only [omega]
    ring
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hf' : 0 < |f| := abs_pos.2 hf
  have n1 : ‖detNum f p k‖ = |f| ^ 3 * Real.sqrt p := by
    rw [hN, norm_mul, norm_pow, norm_mul]
    simp [abs_of_pos hs]
  have n2 : ‖detDen f p‖ = |f| * Real.sqrt p := by
    rw [hD, norm_mul, norm_mul]
    simp [abs_of_pos hs]
  rw [n1, n2]
  have : f ^ 2 = |f| ^ 2 := (sq_abs f).symm
  rw [this]
  field_simp

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_355623.main := ZetaAux.key
