import OMAStatements.S_mo_286922

namespace ZetaAux

open MvPolynomial

def coef : Fin 3 → ℂ := ![1, 2, 3]

lemma coef_ne (i : Fin 3) : coef i ≠ 0 := by
  fin_cases i <;> simp [coef]

end ZetaAux

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_286922.main := by
  classical
  intro n
  refine ⟨fun i => Finset.univ.image (fun j : Fin n => (C (ZetaAux.coef i) * X j : MvPolynomial (Fin n) ℂ)), ?_, ?_, ?_, ?_⟩
  · intro i P hP
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hP
    obtain ⟨j, rfl⟩ := hP
    refine ⟨?_, ?_⟩
    · rw [irreducible_isUnit_mul]
      · exact (MvPolynomial.X_prime (R := ℂ) (i := j)).irreducible
      · exact (isUnit_iff_ne_zero.mpr (ZetaAux.coef_ne i)).map C
    · calc (C (ZetaAux.coef i) * X j : MvPolynomial (Fin n) ℂ).totalDegree
          ≤ (C (ZetaAux.coef i) : MvPolynomial (Fin n) ℂ).totalDegree + (X j : MvPolynomial (Fin n) ℂ).totalDegree :=
            totalDegree_mul _ _
        _ ≤ 2 := by simp [totalDegree_X]
  · rintro P ⟨h0, h1, -⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h0 h1
    obtain ⟨a, rfl⟩ := h0
    obtain ⟨b, hb⟩ := h1
    have := congrArg (eval (Pi.single a (1 : ℂ))) hb
    by_cases hab : a = b
    · subst hab
      simp [ZetaAux.coef] at this
    · simp [ZetaAux.coef, hab] at this
  · intro i j k _ _ _ P hP Q _
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hP
    obtain ⟨a, rfl⟩ := hP
    refine ⟨C (ZetaAux.coef k) * X a, ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨a, rfl⟩
    · intro x hP _
      simp only [map_mul, eval_C, eval_X] at hP ⊢
      rcases mul_eq_zero.mp hP with h | h
      · exact absurd h (ZetaAux.coef_ne i)
      · simp [h]
  · refine ⟨X, MvPolynomial.algebraicIndependent_X _ _, fun i => ⟨0, ?_⟩⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨i, by simp [ZetaAux.coef]⟩
