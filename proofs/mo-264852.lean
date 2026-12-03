import OMAStatements.S_mo_264852

namespace ZetaAux

open Matrix

lemma key (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosSemidef) (hC : C.PosSemidef) (hCu : IsUnit C)
    (x : Fin n → ℝ) :
    (A + B * C⁻¹ * Bᵀ) *ᵥ x = 0 ↔ A *ᵥ x = 0 ∧ Bᵀ *ᵥ x = 0 := by
  have hCi : C⁻¹.PosSemidef := hC.inv
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).1 hCu
  have hmul : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hCdet
  constructor
  · intro h
    have e : x ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ x) =
        x ⬝ᵥ (A *ᵥ x) + (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
      rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x B,
        ← mulVec_transpose B x]
    have h1 : x ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ x) = 0 := by rw [h]; simp
    have n1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
    have n2 : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
      simpa using hCi.dotProduct_mulVec_nonneg (Bᵀ *ᵥ x)
    have z1 : x ⬝ᵥ (A *ᵥ x) = 0 := by linarith
    have z2 : (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) = 0 := by linarith
    have a0 : A *ᵥ x = 0 := (hA.dotProduct_mulVec_zero_iff x).1 (by simpa using z1)
    have c0 : C⁻¹ *ᵥ (Bᵀ *ᵥ x) = 0 :=
      (hCi.dotProduct_mulVec_zero_iff (Bᵀ *ᵥ x)).1 (by simpa using z2)
    refine ⟨a0, ?_⟩
    calc Bᵀ *ᵥ x = (C * C⁻¹) *ᵥ (Bᵀ *ᵥ x) := by rw [hmul, one_mulVec]
      _ = C *ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := (mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [c0, mulVec_zero]
  · rintro ⟨a0, b0⟩
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, b0, a0]
    simp

lemma inj_iff (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Function.Injective M.mulVec ↔ ∀ x, M *ᵥ x = 0 → x = 0 := by
  constructor
  · intro h x hx
    apply h
    simpa using hx
  · intro h x y hxy
    have : M *ᵥ (x - y) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (h _ this)

end ZetaAux

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  intro n m A B C hA hC hCu
  rw [← Matrix.mulVec_injective_iff_isUnit, ZetaAux.inj_iff]
  constructor
  · intro h x y hxy
    have e1 : A *ᵥ x = A *ᵥ y := (Prod.mk.inj hxy).1
    have e2 : Bᵀ *ᵥ x = Bᵀ *ᵥ y := (Prod.mk.inj hxy).2
    have hz : (A + B * C⁻¹ * Bᵀ) *ᵥ (x - y) = 0 := by
      rw [ZetaAux.key n m A B C hA hC hCu, mulVec_sub, mulVec_sub, e1, e2]
      simp
    exact sub_eq_zero.1 (h _ hz)
  · intro hf x hx
    obtain ⟨a0, b0⟩ := (ZetaAux.key n m A B C hA hC hCu x).1 hx
    apply hf
    simp [a0, b0]
