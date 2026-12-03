import OMAStatements.S_mo_199752

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · have hF : F.map (Int.castRingHom ℚ) = (X ^ 2 + 1 : ℚ[X]) := by
      simp [F]
    rw [hF]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [this]; simp
    · intro x hx
      simp [Polynomial.IsRoot] at hx
      nlinarith [sq_nonneg x]
  · have hI : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← C_mul, Complex.I_mul_I]; simp
    simp only [F, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X]
    linear_combination (1 : ℂ[X]) * hI
  · intro H
    refine ⟨(H : ℤ) + 1, H, H + 2, H + 1, ⟨(H : ℝ) + 1, -((H : ℝ) + 2)⟩, ⟨-(H : ℝ), (H : ℝ) + 1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · apply lt_max_of_lt_left; omega
    · apply lt_max_of_lt_right; omega
    · intro r s hrs
      have hre := congrArg Complex.re hrs
      have him := congrArg Complex.im hrs
      simp at hre him
      have hr : (r : ℝ) = 0 := by linear_combination ((H : ℝ) + 1) * hre + (H : ℝ) * him
      have hs : (s : ℝ) = 0 := by linear_combination ((H : ℝ) + 2) * hre + ((H : ℝ) + 1) * him
      exact ⟨by exact_mod_cast hr, by exact_mod_cast hs⟩
    · have e1 : (⟨(H : ℝ) + 1, -((H : ℝ) + 2)⟩ : ℂ) * (((H : ℤ) + 1 : ℤ) : ℂ) + (⟨-(H : ℝ), (H : ℝ) + 1⟩ : ℂ) * (((H : ℤ) + 2 : ℤ) : ℂ) = 1 := by
        apply Complex.ext <;> simp <;> ring
      have e2 : (⟨(H : ℝ) + 1, -((H : ℝ) + 2)⟩ : ℂ) * ((H : ℤ) : ℂ) + (⟨-(H : ℝ), (H : ℝ) + 1⟩ : ℂ) * (((H : ℤ) + 1 : ℤ) : ℂ) = Complex.I := by
        apply Complex.ext <;> simp <;> ring
      calc (X + C Complex.I : ℂ[X]) = C (1 : ℂ) * X + C Complex.I := by simp
        _ = _ := by
          rw [← e1, ← e2]
          simp only [C_add, C_mul]
          ring
    · have e1 : star (⟨(H : ℝ) + 1, -((H : ℝ) + 2)⟩ : ℂ) * (((H : ℤ) + 1 : ℤ) : ℂ) + star (⟨-(H : ℝ), (H : ℝ) + 1⟩ : ℂ) * (((H : ℤ) + 2 : ℤ) : ℂ) = 1 := by
        apply Complex.ext <;> simp <;> ring
      have e2 : star (⟨(H : ℝ) + 1, -((H : ℝ) + 2)⟩ : ℂ) * ((H : ℤ) : ℂ) + star (⟨-(H : ℝ), (H : ℝ) + 1⟩ : ℂ) * (((H : ℤ) + 1 : ℤ) : ℂ) = -Complex.I := by
        apply Complex.ext <;> simp <;> ring
      calc (X - C Complex.I : ℂ[X]) = C (1 : ℂ) * X + C (-Complex.I) := by simp [sub_eq_add_neg]
        _ = _ := by
          rw [← e1, ← e2]
          simp only [C_add, C_mul]
          ring
