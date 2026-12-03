import OMAStatements.S_mo_408552
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_408552.main := by
  intro γ T N κ r r' hγ hN hr hrκ hc F
  have key : ∀ s t, OMA.S_mo_408552.cross (deriv (fun u => F u t) s) (deriv (F s) t) = (1 - t) * r s := by
    intro s t
    have d1 : HasDerivAt (fun u => F u t)
        ((t * r s) • ((-κ s) • T s) + (t * r' s) • N s + T s) s := by
      have h := (hγ s).add (((hr s).const_mul t).smul (hN s))
      refine h.congr_deriv ?_
      abel
    have d2 : HasDerivAt (F s) ((1 * r s) • N s) t := by
      have h := ((hasDerivAt_id t).mul_const (r s)).smul_const (N s)
      exact (h.const_add (γ s))
    rw [d1.deriv, d2.deriv]
    have h1 := hc s
    have h2 := hrκ s
    unfold OMA.S_mo_408552.cross at h1 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linear_combination (r s * (1 - t)) * h1 - (r s * t * ((T s).1 * (N s).2 - (T s).2 * (N s).1)) * h2
  refine ⟨key, fun a b => ?_⟩
  simp only [key]
  have hi : ∀ s, ∫ t in (0 : ℝ)..1, (1 - t) * r s = (1 / 2) * r s := by
    intro s
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    norm_num
  simp only [hi]
  rw [intervalIntegral.integral_const_mul]
