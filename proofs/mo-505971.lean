import OMAStatements.S_mo_505971

namespace ZetaAux
open OMA.S_mo_505971

theorem aux1 (x b c p' q' : ℤ) (h1 : x*p' + b*q' = 0) (h2 : c*p' - x*q' = 0)
    (hne : p' ≠ 0 ∨ q' ≠ 0) :
    ∃ p q : ℤ, IsCoprime p q ∧ x*p + b*q = 0 ∧ c*p - x*q = 0 := by
  have hg : 0 < Int.gcd p' q' := by
    rcases hne with h | h
    · exact Int.gcd_pos_of_ne_zero_left _ h
    · exact Int.gcd_pos_of_ne_zero_right _ h
  obtain ⟨g, p, q, hg0, hpq, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hg1 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  refine ⟨p, q, Int.isCoprime_iff_gcd_eq_one.mpr hpq, ?_, ?_⟩
  · have : (x*p + b*q) * (g:ℤ) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_right hg1
  · have : (c*p - x*q) * (g:ℤ) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_right hg1

theorem aux2 (x b c : ℤ) (h : x^2 + b*c = 0) :
    (b = 0 ∧ x = 0 ∧ c = 0) ∨
      ∃ p q : ℤ, IsCoprime p q ∧ x*p + b*q = 0 ∧ c*p - x*q = 0 := by
  by_cases hbx : b ≠ 0 ∨ x ≠ 0
  · right
    exact aux1 x b c b (-x) (by ring) (by linear_combination h) (by
      rcases hbx with h | h
      · exact Or.inl h
      · exact Or.inr (neg_ne_zero.mpr h))
  · have hbx' : b = 0 ∧ x = 0 := by
      by_contra hh
      exact hbx (by tauto)
    obtain ⟨hb, hx⟩ := hbx'
    by_cases hc : c = 0
    · left; exact ⟨hb, hx, hc⟩
    · right
      exact aux1 x b c x c (by linear_combination h) (by ring) (Or.inr hc)

theorem triangularize (B : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (htr : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) = 2) :
    ∃ A T : Matrix.SpecialLinearGroup (Fin 2) ℤ, IsTriangular T ∧ B = A * T * A⁻¹ := by
  have hdet := B.2
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  have hd : (B : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 2 - (B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 := by
    linarith
  have hx : ((B : Matrix (Fin 2) (Fin 2) ℤ) 0 0 - 1)^2 +
      (B : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (B : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
    rw [hd] at hdet
    linarith [hdet]
  rcases aux2 _ _ _ hx with ⟨hb, hx0, hc⟩ | ⟨p, q, hcop, h1, h2⟩
  · refine ⟨1, 1, Or.inl (by simp), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> omega
  · obtain ⟨u, w, huw⟩ := hcop
    obtain ⟨A, hA⟩ : ∃ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (A : Matrix (Fin 2) (Fin 2) ℤ) = !![p, -w; q, u] :=
      ⟨⟨!![p, -w; q, u], by simp [Matrix.det_fin_two]; linarith⟩, rfl⟩
    refine ⟨A, A⁻¹ * B * A, Or.inl ?_, by group⟩
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hd]
    linear_combination p * h2 - q * h1



theorem triply_good : IsTriplyGood calB := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    have hB' : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) = 2 := hB
    show Matrix.trace _ = 2
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    rw [Matrix.trace_fin_two] at hB' ⊢
    simp
    linarith
  · intro B hB
    have hB' : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) = 2 := hB
    show Matrix.trace _ = 2
    rw [Matrix.SpecialLinearGroup.coe_transpose, Matrix.trace_transpose]
    exact hB'
  · intro A B hB
    have hB' : Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℤ) = 2 := hB
    show Matrix.trace _ = 2
    have h1 : ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
        (A : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    exact hB'

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_505971.main :=
  ⟨ZetaAux.triply_good, fun B hB => ZetaAux.triangularize B hB⟩
