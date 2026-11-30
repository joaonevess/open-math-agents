import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1

namespace A9Mo3

lemma alg_ofReal {x : ℝ} (hx : IsAlgebraic ℚ x) : IsAlgebraic ℚ (x : ℂ) := by
  have : IsAlgebraic ℚ (algebraMap ℝ ℂ x) := hx.algebraMap
  simpa using this

lemma exp_mul_log (t : ℝ) (b : ℝ) (hb : 0 < b) :
    Complex.exp ((t : ℂ) * (Real.log b : ℂ)) = (((b : ℝ) ^ t : ℝ) : ℂ) := by
  rw [Real.rpow_def_of_pos hb, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem key (t : ℝ) (h2 : IsAlgebraic ℚ ((2 : ℝ) ^ t)) (h3 : IsAlgebraic ℚ ((3 : ℝ) ^ t)) :
    ∀ i j : Fin 2, IsAlgebraic ℚ (Complex.exp
        ((![1, (t : ℂ)] i) * (![(Real.log 2 : ℂ), (Real.log 3 : ℂ)] j))) := by
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_mul]
    have := exp_mul_log 1 2 (by norm_num)
    simp only [Complex.ofReal_one, one_mul, Real.rpow_one] at this
    rw [this]
    exact alg_ofReal (by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2))
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, one_mul, Fin.mk_one,
      Matrix.cons_val_one]
    have := exp_mul_log 1 3 (by norm_num)
    simp only [Complex.ofReal_one, one_mul, Real.rpow_one] at this
    rw [this]
    exact alg_ofReal (by simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 3))
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one,
      Matrix.cons_val_one]
    rw [exp_mul_log t 2 (by norm_num)]
    exact alg_ofReal h2
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [exp_mul_log t 3 (by norm_num)]
    exact alg_ofReal h3

end A9Mo3

theorem OMA.solution : OMA.R_Mathoverflow17560_mathoverflow_17560_R1_H2_R1.H3 := by
  intro x h2 h3 i j
  obtain ⟨m, hm⟩ := h2
  obtain ⟨k, hk⟩ := h3
  have h2' : IsAlgebraic ℚ ((2 : ℝ) ^ x) := by
    rw [hm]
    exact isAlgebraic_natCast m
  have h3' : IsAlgebraic ℚ ((3 : ℝ) ^ x) := by
    rw [hk]
    exact isAlgebraic_natCast k
  have := A9Mo3.key x h2' h3' i j
  simpa [Transcendental] using this
