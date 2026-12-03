import OMAStatements.S_mo_454369

open OMA.S_mo_454369 Complex

namespace ZetaAux

lemma rpow_eq (x : ℝ) :
    (Real.exp (-Real.pi * Real.sqrt 1)) ^ x = Real.exp (-Real.pi * x) := by
  rw [Real.sqrt_one, mul_one, ← Real.exp_mul]

lemma term2 (n : ℤ) :
    ((Real.exp (-Real.pi * Real.sqrt 1) ^ (((n : ℝ) + 1 / 2) ^ 2) : ℝ) : ℂ)
      = cexp (-(Real.pi : ℂ) / 4) * jacobiTheta₂_term (-n) (-I / 2) I := by
  rw [rpow_eq, jacobiTheta₂_term, ← Complex.exp_add]
  push_cast
  congr 1
  linear_combination (-((Real.pi : ℂ) * n + (Real.pi : ℂ) * n ^ 2)) * Complex.I_sq

lemma term4 (n : ℤ) :
    (((-1 : ℝ) ^ n * Real.exp (-Real.pi * Real.sqrt 1) ^ ((n : ℝ) ^ 2) : ℝ) : ℂ)
      = jacobiTheta₂_term n (1 / 2) I := by
  rw [rpow_eq, jacobiTheta₂_term]
  have h1 : ((-1 : ℂ)) ^ n = cexp (n * ((Real.pi : ℂ) * I)) := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast
  rw [h1, ← Complex.exp_add]
  congr 1
  linear_combination (-((Real.pi : ℂ) * n ^ 2)) * Complex.I_sq

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_454369.main := by
  have h4 : ((theta4 (Real.exp (-Real.pi * Real.sqrt 1)) : ℝ) : ℂ) = jacobiTheta₂ (1 / 2) I := by
    unfold theta4 jacobiTheta₂
    rw [Complex.ofReal_tsum]
    exact tsum_congr ZetaAux.term4
  have h2 : ((theta2 (Real.exp (-Real.pi * Real.sqrt 1)) : ℝ) : ℂ)
      = cexp (-(Real.pi : ℂ) / 4) * jacobiTheta₂ (-I / 2) I := by
    unfold theta2 jacobiTheta₂
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    have := (Equiv.neg ℤ).tsum_eq (fun n : ℤ => cexp (-(Real.pi : ℂ) / 4) * jacobiTheta₂_term n (-I / 2) I)
    rw [← this]
    exact tsum_congr ZetaAux.term2
  have hfe := jacobiTheta₂_functional_equation (1 / 2) I
  have e0 : (-I * I : ℂ) = 1 := by simp
  have e1 : (1 : ℂ) / (-I * I) ^ (1 / 2 : ℂ) = 1 := by
    rw [e0, Complex.one_cpow, div_one]
  have e2 : -(Real.pi : ℂ) * I * (1 / 2) ^ 2 / I = -(Real.pi : ℂ) / 4 := by
    have := Complex.I_ne_zero
    field_simp <;> ring
  have e3 : (1 / 2 : ℂ) / I = -I / 2 := by
    rw [div_eq_mul_inv, Complex.inv_I]; ring
  have e4 : (-1 : ℂ) / I = I := by
    rw [div_eq_mul_inv, Complex.inv_I]; ring
  rw [e1, e2, e3, e4, one_mul] at hfe
  have hθ : theta4 (Real.exp (-Real.pi * Real.sqrt 1)) = theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    apply Complex.ofReal_injective
    rw [h4, h2]; exact hfe
  have hsum : Summable (fun n : ℤ => jacobiTheta₂_term n (-I / 2) I) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr (by simp)
  have hsumA : Summable (fun n : ℤ =>
      Real.exp (-Real.pi * Real.sqrt 1) ^ (((n : ℝ) + 1 / 2) ^ 2)) := by
    rw [← Complex.summable_ofReal]
    simp_rw [ZetaAux.term2]
    exact ((Equiv.neg ℤ).summable_iff.mpr hsum).mul_left _
  have hpos : 0 < theta2 (Real.exp (-Real.pi * Real.sqrt 1)) := by
    unfold theta2
    exact hsumA.tsum_pos (fun n => by positivity) 0 (by positivity)
  show theta4 _ / theta2 _ - 1 = 0
  rw [hθ, div_self hpos.ne', sub_self]
