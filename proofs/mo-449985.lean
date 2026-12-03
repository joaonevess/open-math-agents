import OMAStatements.S_mo_449985
import Mathlib

namespace ZetaAux449985
open OMA.S_mo_449985

theorem sol : type_of% @OMA.S_mo_449985.main := by
  have hne : ∀ x : ℝ, 1 + Real.exp (-x) ≠ 0 := fun x => by positivity
  have hf : ContDiff ℝ ⊤ f := by
    unfold f
    exact ContDiff.div contDiff_const (by fun_prop) hne
  have hh : ContDiff ℝ ⊤ h := by
    unfold h
    exact ContDiff.div (by fun_prop) (by fun_prop) (fun x => pow_ne_zero 4 (hne x))
  have hd : ∀ x : ℝ, HasDerivAt f (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-x)) x := by
      have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1
      simpa using this
    have h2 : HasDerivAt (fun y : ℝ => (1 + Real.exp (-y))⁻¹) (- -Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := h1.inv (hne x)
    have hfe : f = fun y : ℝ => (1 + Real.exp (-y))⁻¹ := by
      funext y; simp [f]
    rw [hfe]
    exact h2.congr_deriv (by ring)
  refine ⟨fun x => ?_, hh, hf, ⟨0, 1, ?_⟩, hd, fun x => ?_⟩
  · unfold h; positivity
  · unfold f
    simp
    have h := Real.exp_lt_exp.mpr (show (-1:ℝ) < 0 by norm_num)
    rw [Real.exp_zero] at h
    exact h.ne'
  · rw [(hd x).deriv]
    unfold f h
    have := hne x
    have h3 : Real.exp (-x) ≠ 0 := (Real.exp_pos _).ne'
    field_simp

end ZetaAux449985

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := ZetaAux449985.sol
