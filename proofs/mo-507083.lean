import OMAStatements.S_mo_507083
import Mathlib

namespace ZetaAux507083

open MvPolynomial

theorem notfactor (c : ℝ) (a b d : Fin 4 → ℝ) (F : MvPolynomial (Fin 3) ℝ)
    (hF : ∀ x t : ℝ, eval ![x, 0, t] F = 2 * t ^ 2 * (t ^ 2 + 16 * x ^ 2))
    (h : F = C c * ∏ i, (C (a i) * (X 0 : MvPolynomial (Fin 3) ℝ) + C (b i) * X 1 + C (d i) * X 2)) :
    False := by
  have key : ∀ x t : ℝ, 2 * t ^ 2 * (t ^ 2 + 16 * x ^ 2) = c * ∏ i, (a i * x + d i * t) := by
    intro x t
    rw [← hF x t, h]
    simp
  have ha : ∀ i, a i = 0 := by
    intro i
    have := key (-(d i)) (a i)
    have hz : ∏ j, (a j * (-(d i)) + d j * a i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      ring
    rw [hz] at this
    simp at this
    rcases this with h | h
    · exact h
    · have h2 : a i ^ 2 = 0 := by nlinarith [sq_nonneg (d i), sq_nonneg (a i)]
      exact pow_eq_zero_iff (two_ne_zero) |>.mp h2
  have h1 := key 1 1
  have h0 := key 0 1
  simp [ha] at h1 h0
  linarith

end ZetaAux507083

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_507083.main := by
  intro x y t L
  refine ⟨∏ j, (L j + t) + ∏ j, (L j - t), ?_, ?_, ?_⟩
  · intro a b
    simp [Fin.prod_univ_four, L, x, y, t]
    ring
  · intro z i
    constructor
    · intro hi
      have h0 : eval z (∏ j, (L j + t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [map_add, h0, zero_add, map_prod]
    · intro hi
      have h0 : eval z (∏ j, (L j - t)) = 0 := by
        rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [map_add, h0, add_zero, map_prod]
  · rintro ⟨c, a, b, d, h⟩
    refine ZetaAux507083.notfactor c a b d _ ?_ h
    intro x' t'
    simp [Fin.prod_univ_four, L, x, y, t]
    ring
