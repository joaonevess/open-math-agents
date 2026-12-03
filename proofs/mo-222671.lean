import OMAStatements.S_mo_222671
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro h
  letI : LieRing ℂ := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ ℂ := LieAlgebra.ofAssociativeAlgebra
  have hv : OMA.S_mo_222671.secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    have e2 : ∀ y : ℂ, b 1 y = y * b 1 1 := fun y => by
      simpa [mul_comm] using map_smul (b 1) y (1 : ℂ)
    have e1 : ∀ x : ℂ, b x = x • b 1 := fun x => by
      simpa using map_smul b x (1 : ℂ)
    have h1 : b x y = x * (y * b 1 1) := by
      rw [e1 x, LinearMap.smul_apply, e2 y]; rfl
    rw [h1, hb 1]
    simp [Ring.lie_def]
  have hs := h ℂ ℂ hv
  have hab : IsLieAbelian ℂ := ⟨fun x y => by simp [Ring.lie_def, mul_comm]⟩
  have h2 : LieAlgebra.radical ℂ ℂ = ⊤ := LieAlgebra.radical_eq_top_of_isSolvable ℂ ℂ
  have h3 : LieAlgebra.radical ℂ ℂ = ⊥ := LieAlgebra.HasTrivialRadical.radical_eq_bot
  rw [h2] at h3
  have : (1 : ℂ) ∈ (⊤ : LieIdeal ℂ ℂ) := trivial
  rw [h3] at this
  simp at this
