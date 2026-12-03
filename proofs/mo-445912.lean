import OMAStatements.S_mo_445912
import Mathlib

open scoped InnerProductSpace

namespace ZetaAux445912

theorem key {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V) (hsym : ∀ x y : V, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ)
    (a b : ℝ) (x y : V) (hx : T x = a • x - b • y) (hy : T y = a • y + b • x)
    (hxy : (x, y) ≠ (0, 0)) : b = 0 := by
  have h1 := hsym x y
  rw [hx, hy] at h1
  simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  have h2 : b * (‖x‖ ^ 2 + ‖y‖ ^ 2) = 0 := by linarith
  have h3 : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    by_contra hneg
    have hx0 : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hy0 : ‖y‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    have hx1 : x = 0 := by simpa using hx0
    have hy1 : y = 0 := by simpa using hy0
    exact hxy (by rw [hx1, hy1])
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd h h3.ne'

end ZetaAux445912

theorem OMA.solution : type_of% @OMA.S_mo_445912.main := by
  intro V _ _ T hsym
  refine ⟨fun a b x y hx hy hxy => ZetaAux445912.key T hsym a b x y hx hy hxy, ?_⟩
  intro a b
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hb := ZetaAux445912.key T hsym a b x y hx hy hxy
    subst hb
    by_cases hx0 : x = 0
    · subst hx0
      have hy0 : y ≠ 0 := by
        intro h; exact hxy (by rw [h])
      exact ⟨rfl, y, hy0, by simpa using hy⟩
    · exact ⟨rfl, x, hx0, by simpa using hx⟩
  · rintro ⟨rfl, v, hv, hTv⟩
    refine ⟨v, 0, ?_, ?_, ?_⟩
    · intro h
      exact hv (congrArg Prod.fst h)
    · simp [hTv]
    · simp
