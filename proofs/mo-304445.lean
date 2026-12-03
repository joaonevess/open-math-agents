import OMAStatements.S_mo_304445
import Mathlib

namespace ZetaAux304445

theorem hd : deriv (fun s : ℂ => 2 * riemannZeta (2 * s)) 0
    = -(2 * ((Real.log (2 * Real.pi) : ℝ) : ℂ)) := by
  have h1 : HasDerivAt riemannZeta (deriv riemannZeta (2 * 0)) (2 * 0 : ℂ) :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (fun s : ℂ => 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul 2
  have h3 := (h1.comp 0 h2).const_mul (2 : ℂ)
  rw [show (fun s : ℂ => 2 * riemannZeta (2 * s)) = fun s => 2 * (riemannZeta ∘ fun s => 2 * s) s from rfl]
  rw [h3.deriv]
  simp only [mul_zero, deriv_riemannZeta_zero]
  have hl : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    rfl
  rw [hl]
  ring

theorem expval : Complex.exp (2 * ((Real.log (2 * Real.pi) : ℝ) : ℂ)) = ((2 * Real.pi) ^ 2 : ℝ) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  have : (2 : ℂ) * ((Real.log (2 * Real.pi) : ℝ) : ℂ) = (((Real.log ((2 * Real.pi) ^ 2)) : ℝ) : ℂ) := by
    rw [Real.log_pow]; push_cast; ring
  rw [this, ← Complex.ofReal_exp, Real.exp_log (by positivity)]

end ZetaAux304445

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304445.main) := by
  intro h
  rw [ZetaAux304445.hd, neg_neg, ZetaAux304445.expval] at h
  have h2 : (2 * Real.pi) ^ 2 = 2 * Real.pi := by exact_mod_cast h
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith
