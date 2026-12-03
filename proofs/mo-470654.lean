import OMAStatements.S_mo_470654

open OMA.S_mo_470654

open scoped ComplexOrder
open Matrix

namespace ZetaA7

theorem pencil_isUnit {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ)
    (hM : M.IsHermitian) (z : ℂ) (hz : z.im ≠ 0) :
    IsUnit (Matrix.scalar J z - M) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have h2 : M *ᵥ v = z • v := by
    have : (Matrix.scalar J z - M) *ᵥ v = z • v - M *ᵥ v := by
      rw [Matrix.sub_mulVec]
      congr 1
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [this] at hMv
    exact (sub_eq_zero.mp hMv).symm
  have h1 := hM.im_star_dotProduct_mulVec_self v
  have h3 := (Matrix.isHermitian_one (α := ℂ) (n := J)).im_star_dotProduct_mulVec_self v
  have h4 : 0 < star v ⬝ᵥ v := by
    exact Matrix.dotProduct_star_self_pos_iff.mpr hv
  have h4' : (0 : ℝ) < (star v ⬝ᵥ v).re := by
    have := (Complex.lt_def.mp h4).1
    simpa using this
  rw [h2, dotProduct_smul, smul_eq_mul] at h1
  simp only [Matrix.one_mulVec] at h3
  simp only [RCLike.im_to_complex, RCLike.re_to_complex] at h1 h3
  rw [Complex.mul_im, h3, mul_zero, zero_add] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact hz h
  · linarith [h4']

end ZetaA7

theorem OMA.solution : type_of% @OMA.S_mo_470654.main := by
  intro I _ _ D H E hD hH z hz A B C K P S
  have hKu : IsUnit K := ZetaA7.pencil_isUnit D hD z hz
  have hPeq : P = Matrix.scalar (Fin 2 ⊕ I) z - Matrix.fromBlocks H E Eᴴ D := by
    show Matrix.fromBlocks (pencil z H) (-E) (-Eᴴ) (pencil z D) = _
    unfold pencil
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.fromBlocks, Matrix.scalar_apply, Matrix.diagonal_apply]
  have hPu : IsUnit P := by
    rw [hPeq]
    exact ZetaA7.pencil_isUnit _ (Matrix.IsHermitian.fromBlocks hH rfl hD) z hz
  have hKd : IsUnit K.det := (Matrix.isUnit_iff_isUnit_det K).mp hKu
  let _ : Invertible K := Matrix.invertibleOfIsUnitDet K hKd
  have hdet : P.det = K.det * S.det := by
    have := Matrix.det_fromBlocks₂₂ A B C K
    rw [Matrix.invOf_eq_nonsing_inv] at this
    exact this
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPu
  have hSd : IsUnit S.det := by
    rw [hdet] at hPd
    exact isUnit_of_mul_isUnit_right hPd
  have hSu : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hSd
  have hKK : K * K⁻¹ = 1 := Matrix.mul_nonsing_inv K hKd
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hSd
  refine ⟨hKu, hSu, hdet, ?_⟩
  apply Matrix.inv_eq_right_inv
  show Matrix.fromBlocks A B C K * _ = 1
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  have hSdef : S = A - B * K⁻¹ * C := rfl
  have e11 : A * S⁻¹ + B * -(K⁻¹ * C * S⁻¹) = 1 := by
    have : A * S⁻¹ + B * -(K⁻¹ * C * S⁻¹) = (A - B * K⁻¹ * C) * S⁻¹ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [this, ← hSdef, hSS]
  have e12 : A * -(S⁻¹ * B * K⁻¹) + B * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) = 0 := by
    have : A * -(S⁻¹ * B * K⁻¹) + B * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹)
        = -((A - B * K⁻¹ * C) * S⁻¹) * B * K⁻¹ + B * K⁻¹ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [this, ← hSdef, hSS]
    simp
  have e21 : C * S⁻¹ + K * -(K⁻¹ * C * S⁻¹) = 0 := by
    have : C * S⁻¹ + K * -(K⁻¹ * C * S⁻¹) = C * S⁻¹ - (K * K⁻¹) * C * S⁻¹ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [this, hKK]
    simp
  have e22 : C * -(S⁻¹ * B * K⁻¹) + K * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹) = 1 := by
    have : C * -(S⁻¹ * B * K⁻¹) + K * (K⁻¹ + K⁻¹ * C * S⁻¹ * B * K⁻¹)
        = -(C * S⁻¹ * B * K⁻¹) + (K * K⁻¹) + (K * K⁻¹) * C * S⁻¹ * B * K⁻¹ := by simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [this, hKK]
    simp
  rw [e11, e12, e21, e22]
