import OMAStatements.S_mo_104924

namespace ZetaAux104924

open OMA.S_mo_104924

theorem H_sq (z : ℂ) : H z * H z = (z ^ 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem E_sq (v : ℂ → Fin 2 → ℂ) (E : ℂ → ℂ)
    (h : ∀ z, Matrix.mulVec (H z) (v z) = E z • v z) (z : ℂ) :
    (E z ^ 2 - (z ^ 2 + 1)) • v z = 0 := by
  have h1 : (H z).mulVec ((H z).mulVec (v z)) = (H z * H z).mulVec (v z) := by
    rw [Matrix.mulVec_mulVec]
  rw [h z, Matrix.mulVec_smul, h z, H_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  rw [sub_smul, pow_two, mul_smul, h1, sub_self]

end ZetaAux104924

theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hv0, h⟩
  have hne : ∀ᶠ z in nhds Complex.I, v z ≠ 0 := hv.continuous.continuousAt.eventually_ne hv0
  have hEq : ∀ᶠ z in nhds Complex.I, E z ^ 2 = z ^ 2 + 1 := by
    filter_upwards [hne] with z hz
    rcases smul_eq_zero.1 (ZetaAux104924.E_sq v E h z) with h' | h'
    · exact sub_eq_zero.1 h'
    · exact absurd h' hz
  have hE0 : E Complex.I ^ 2 = Complex.I ^ 2 + 1 := hEq.self_of_nhds
  have hEI : E Complex.I = 0 := by
    have : E Complex.I ^ 2 = 0 := by rw [hE0, Complex.I_sq]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have d1 : HasDerivAt (E ^ 2) (2 * E Complex.I * deriv E Complex.I) Complex.I := by
    have := (hE.differentiableAt (x := Complex.I)).hasDerivAt.pow 2
    simpa using this
  have d2 : HasDerivAt (fun z : ℂ => z ^ 2 + 1) (2 * Complex.I) Complex.I := by
    have := ((hasDerivAt_id Complex.I).pow 2).add_const 1
    simpa using this
  have d3 : HasDerivAt (fun z : ℂ => z ^ 2 + 1) (2 * E Complex.I * deriv E Complex.I)
      Complex.I :=
    d1.congr_of_eventuallyEq (hEq.mono fun z hz => hz.symm)
  have := d2.unique d3
  rw [hEI] at this
  simp at this
