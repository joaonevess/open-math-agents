import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1

namespace A7Jac

open MvPolynomial

variable {k : Type} [CommRing k]

lemma comp_assoc {σ τ ι κ : Type} (F : RegularFunction k σ τ) (G : RegularFunction k τ ι)
    (H : RegularFunction k ι κ) : (F.comp G).comp H = F.comp (G.comp H) := by
  funext i
  simp only [RegularFunction.comp]
  rw [bind₁_bind₁]
  rfl

lemma comp_id {σ τ : Type} (F : RegularFunction k σ τ) :
    F.comp (RegularFunction.id k τ) = F := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id]

lemma id_comp {σ τ : Type} (G : RegularFunction k σ τ) :
    (RegularFunction.id k σ).comp G = G := by
  funext i
  simp [RegularFunction.comp, RegularFunction.id, bind₁_X_left]

end A7Jac

open MvPolynomial in
theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1.H1 := by
  intro hyp k _ _ F hF
  obtain ⟨c, hc, hdet⟩ := hF
  let A : RegularFunction k (Fin 2) (Fin 2) :=
    ![C c⁻¹ * (X 0 - C (constantCoeff (F 0))), X 1 - C (constantCoeff (F 1))]
  let B : RegularFunction k (Fin 2) (Fin 2) :=
    ![C c * X 0 + C (constantCoeff (F 0)), X 1 + C (constantCoeff (F 1))]
  have hAB : A.comp B = RegularFunction.id k (Fin 2) := by
    funext i
    fin_cases i
    · simp only [RegularFunction.comp, RegularFunction.id, A, B]
      simp
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
      ring
    · simp [RegularFunction.comp, RegularFunction.id, A, B]
  have e0 : (F.comp A) 0 = C c⁻¹ * (F 0 - C (constantCoeff (F 0))) := by
    simp [RegularFunction.comp, A]
  have e1 : (F.comp A) 1 = F 1 - C (constantCoeff (F 1)) := by
    simp [RegularFunction.comp, A]
  have hconst : ∀ i : Fin 2, constantCoeff ((F.comp A) i) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [e0]; simp
    · rw [e1]; simp
  have hdet0 : (F.comp A).Jacobian.det = 1 := by
    rw [Matrix.det_fin_two] at hdet ⊢
    simp only [RegularFunction.Jacobian, Matrix.of_apply] at hdet ⊢
    rw [e0, e1]
    simp only [pderiv_C_mul, map_sub, pderiv_C, sub_zero]
    calc _ = C c⁻¹ * (pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 0 (F 1) * pderiv 1 (F 0)) := by
            ring
      _ = C c⁻¹ * C c := by rw [hdet]
      _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  obtain ⟨G₀, h1, h2⟩ := hyp (F.comp A) hconst hdet0
  refine ⟨A.comp G₀, ?_, ?_⟩
  · calc (A.comp G₀).comp F = ((A.comp G₀).comp F).comp (A.comp B) := by
          rw [hAB, A7Jac.comp_id]
      _ = A.comp ((G₀.comp (F.comp A)).comp B) := by
          simp only [A7Jac.comp_assoc]
      _ = A.comp B := by rw [h1, A7Jac.id_comp]
      _ = RegularFunction.id k (Fin 2) := hAB
  · rw [← A7Jac.comp_assoc, h2]
