import OMAStatements.S_mo_156323

namespace ZetaAux

theorem detE {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (hA : A ^ r = 0) (x : ℂ) :
    (Matrix.scalar (Fin r) x - (1 - A)).det = (x - 1) ^ r := by
  have hnil : IsNilpotent (-A) := ⟨r, by rw [neg_pow, hA]; simp⟩
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil
  have h2 : (-A).charpoly = Polynomial.X ^ r := by
    have := h1.eq_zero
    rw [sub_eq_zero] at this
    simpa using this
  have h3 := Matrix.eval_charpoly (-A) (x - 1)
  rw [h2] at h3
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at h3
  have h4 : Matrix.scalar (Fin r) x - (1 - A) = Matrix.scalar (Fin r) (x - 1) - -A := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      ring
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply, h, Matrix.one_apply]
  rw [h4]
  exact h3.symm

theorem key {n r : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin r) ℂ)
    (C : Matrix (Fin r) (Fin n) ℂ) (A : Matrix (Fin r) (Fin r) ℂ) (hA : A ^ r = 0)
    (x : ℂ) (hx : x ≠ 1) :
    (OMA.S_mo_156323.splitMatrix D B C A).charpoly.eval x =
      (x - 1) ^ r * ((OMA.S_mo_156323.pathMatrix D B C A (1 - x)⁻¹).charpoly.eval x) := by
  have h1x : (1 - x) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
  have hzx : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ h1x
  set z : ℂ := (1 - x)⁻¹ with hz
  set E : Matrix (Fin r) (Fin r) ℂ := Matrix.scalar (Fin r) x - (1 - A) with hE
  set S : Matrix (Fin r) (Fin r) ℂ := ∑ j ∈ Finset.range r, (z • A) ^ j with hS
  set F : Matrix (Fin r) (Fin r) ℂ := -(z • S) with hF
  have hzA : (z • A) ^ r = 0 := by rw [smul_pow, hA, smul_zero]
  have e1 : E = (-(1 - x)) • (1 - z • A) := by
    rw [hE]
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
      linear_combination (-(A i i)) * hzx
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply, h, Matrix.one_apply]
      linear_combination (-(A i j)) * hzx
  have hEF : E * F = 1 := by
    rw [e1, hF]
    have h2 : (1 - z • A) * S = 1 := by
      have := mul_neg_geom_sum (z • A) r
      rw [hzA] at this
      simpa [hS] using this
    calc ((-(1 - x)) • (1 - z • A)) * (-(z • S))
        = (z * (1 - x)) • ((1 - z • A) * S) := by
          simp only [Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul, smul_neg,
            neg_smul, neg_neg, smul_smul]
      _ = 1 := by rw [h2, mul_comm, hzx, one_smul]
  let _ : Invertible E := invertibleOfRightInverse E F hEF
  have hinv : ⅟E = F := invOf_eq_right_inv hEF
  have hblock : Matrix.scalar (Fin n ⊕ Fin r) x - OMA.S_mo_156323.splitMatrix D B C A =
      Matrix.fromBlocks (Matrix.scalar (Fin n) x - D) (-B) C E := by
    ext (i | i) (j | j)
    · by_cases h : i = j <;>
        simp [OMA.S_mo_156323.splitMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, h]
    · simp [OMA.S_mo_156323.splitMatrix]
    · simp [OMA.S_mo_156323.splitMatrix]
    · rw [hE]
      by_cases h : i = j <;>
        simp [OMA.S_mo_156323.splitMatrix, Matrix.scalar_apply, Matrix.diagonal_apply, h]
  rw [Matrix.eval_charpoly, hblock, Matrix.det_fromBlocks₂₂, hinv, hE, detE A hA x,
    Matrix.eval_charpoly]
  congr 2
  rw [hF, OMA.S_mo_156323.pathMatrix]
  simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  rw [← hS]
  abel

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_156323.main := by
  intro n r D B C A hA x hx
  exact ZetaAux.key D B C A hA x hx
