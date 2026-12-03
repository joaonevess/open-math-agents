import OMAStatements.S_mo_379949

namespace ZetaAux379949

open Matrix

theorem mp_aux {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]
    [DecidableEq m] [DecidableEq n] [DecidableEq r]
    (B : Matrix m r ℂ) (C : Matrix r n ℂ) (Hi Gi : Matrix r r ℂ)
    (hH : C * Cᴴ * Hi = 1) (hG : Gi * (Bᴴ * B) = 1)
    (hHi : Hiᴴ = Hi) (hGi : Giᴴ = Gi) :
    OMA.S_mo_379949.IsMoorePenrose (B * C) (Cᴴ * Hi * Gi * Bᴴ) := by
  unfold OMA.S_mo_379949.IsMoorePenrose
  have e1 : B * C * (Cᴴ * Hi * Gi * Bᴴ) = B * Gi * Bᴴ := by
    have : B * C * (Cᴴ * Hi * Gi * Bᴴ) = B * (C * Cᴴ * Hi) * Gi * Bᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, hH, Matrix.mul_one]
  have e2 : Cᴴ * Hi * Gi * Bᴴ * (B * C) = Cᴴ * Hi * C := by
    have : Cᴴ * Hi * Gi * Bᴴ * (B * C) = Cᴴ * Hi * (Gi * (Bᴴ * B)) * C := by
      simp only [Matrix.mul_assoc]
    rw [this, hG, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]
    have : B * Gi * Bᴴ * (B * C) = B * (Gi * (Bᴴ * B)) * C := by simp only [Matrix.mul_assoc]
    rw [this, hG, Matrix.mul_one]
  · rw [e2]
    have : Cᴴ * Hi * C * (Cᴴ * Hi * Gi * Bᴴ) = Cᴴ * Hi * (C * Cᴴ * Hi) * Gi * Bᴴ := by
      simp only [Matrix.mul_assoc]
    rw [this, hH, Matrix.mul_one]
  · rw [e1]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGi,
      Matrix.mul_assoc]
  · rw [e2]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hHi,
      Matrix.mul_assoc]

end ZetaAux379949

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  apply ZetaAux379949.mp_aux B C
  · exact Matrix.mul_nonsing_inv _ hC
  · exact Matrix.nonsing_inv_mul _ hB
  · rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
