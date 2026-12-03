import OMAStatements.S_mo_260997
import Mathlib

open scoped Kronecker Matrix

namespace ZetaAux260997

variable {G I J K : Type} [Group G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]

noncomputable def M (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ)
    (g : G) : Matrix ((I × J) × K) ((I × J) × K) ℂ :=
  (ρ g ⊗ₖ τ g) ⊗ₖ υ g

theorem M_mul (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ)
    (g h : G) : M ρ τ υ (g * h) = M ρ τ υ g * M ρ τ υ h := by
  simp only [M, map_mul, Matrix.mul_kronecker_mul]

noncomputable def P (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ) :
    Matrix ((I × J) × K) ((I × J) × K) ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g, M ρ τ υ g

theorem card_ne : (Fintype.card G : ℂ) ≠ 0 := by
  exact_mod_cast Fintype.card_ne_zero

theorem M_P (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ) (g : G) :
    M ρ τ υ g * P ρ τ υ = P ρ τ υ := by
  have key : M ρ τ υ g * ∑ h, M ρ τ υ h = ∑ h, M ρ τ υ h := by
    rw [Matrix.mul_sum]
    simp_rw [← M_mul]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  unfold P
  rw [Matrix.mul_smul, key]

theorem P_P (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ) :
    P ρ τ υ * P ρ τ υ = P ρ τ υ := by
  have h : P ρ τ υ * P ρ τ υ = ((Fintype.card G : ℂ)⁻¹) • ∑ g, (M ρ τ υ g * P ρ τ υ) := by
    calc P ρ τ υ * P ρ τ υ = (((Fintype.card G : ℂ)⁻¹) • ∑ g, M ρ τ υ g) * P ρ τ υ := rfl
      _ = _ := by rw [Matrix.smul_mul, Matrix.sum_mul]
  rw [h]
  simp_rw [M_P]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_ne, one_smul]

theorem P_mulVec (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ)
    (v : (I × J) × K → ℂ) (hv : ∀ g, M ρ τ υ g *ᵥ v = v) : P ρ τ υ *ᵥ v = v := by
  unfold P
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp_rw [hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ card_ne, one_smul]

theorem main_gen (ρ : G →* Matrix I I ℂ) (τ : G →* Matrix J J ℂ) (υ : G →* Matrix K K ℂ) :
    ∃ P : Matrix ((I × J) × K) ((I × J) × K) ℂ,
      (∀ v : (I × J) × K → ℂ,
        (∃ w, P *ᵥ w = v) ↔ ∀ g, ((ρ g ⊗ₖ τ g) ⊗ₖ υ g) *ᵥ v = v) ∧
      P * P = P ∧
      ∀ h k : G,
        (Fintype.card G : ℂ)⁻¹ *
          (∑ g, (ρ g).trace * (τ (g * h)).trace * (υ (g * k)).trace) =
          (P * ((1 ⊗ₖ τ h) ⊗ₖ υ k)).trace := by
  refine ⟨P ρ τ υ, ?_, P_P ρ τ υ, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩ g
      rw [Matrix.mulVec_mulVec]
      exact congrArg (fun A => A *ᵥ w) (M_P ρ τ υ g)
    · intro hv
      exact ⟨v, P_mulVec ρ τ υ v hv⟩
  · intro h k
    unfold P
    rw [Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl (fun g _ => ?_)
    simp only [M, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, mul_one, map_mul]

end ZetaAux260997

theorem OMA.solution : type_of% @OMA.S_mo_260997.main := by
  intro G I J K _ _ _ _ _ _ _ _ ρ τ υ
  exact ZetaAux260997.main_gen ρ τ υ
