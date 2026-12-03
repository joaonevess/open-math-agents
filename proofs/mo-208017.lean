import OMAStatements.S_mo_208017

namespace ZetaAux

open OMA.S_mo_208017

lemma comp_mono (φ : Fin 2 → Level11Form 2) (d : Fin 2 →₀ ℕ) (c : ℂ) (hd : d 0 + d 1 ≤ 2) :
    (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i))
      (MvPolynomial.monomial d c)) (((2 : ℕ) : ℤ) * 4) = 0 := by
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    ModularForm.directSum_of_pow, ModularForm.directSum_of_pow, DirectSum.of_mul_of,
    ← Algebra.smul_def]
  rw [DFinsupp.smul_apply, DirectSum.of_eq_of_ne, smul_zero]
  omega

end ZetaAux

open OMA.S_mo_208017 in
theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP heq
  have h8 := congrArg (fun x => x (((2 : ℕ) : ℤ) * 4)) heq
  simp only at h8
  rw [ModularForm.directSum_of_pow, DirectSum.of_eq_same] at h8
  have hR : (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P)
      (((2 : ℕ) : ℤ) * 4) = 0 := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum, DFinsupp.finsetSum_apply]
    apply Finset.sum_eq_zero
    intro d hd
    apply ZetaAux.comp_mono
    have := MvPolynomial.le_totalDegree hd
    rw [hP, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
    exact this
  rw [hR] at h8
  apply hC
  ext τ
  have h9 := DFunLike.congr_fun h8 τ
  simp only [ModularForm.coe_pow, Pi.pow_apply, ModularForm.zero_apply] at h9
  simpa using h9
