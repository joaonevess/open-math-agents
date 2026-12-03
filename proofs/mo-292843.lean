import OMAStatements.S_mo_292843
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

namespace ZetaAux
open Matrix OMA.S_mo_292843

lemma sym {ι : Type} [Fintype ι] (H : Matrix ι ι ℝ) (hH : Hᵀ = H) (p q : ι → ℝ) :
    (H *ᵥ p) ⬝ᵥ q = p ⬝ᵥ (H *ᵥ q) := by
  rw [dotProduct_comm (H *ᵥ p) q, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH,
    dotProduct_comm]

lemma adj {ι : Type} [Fintype ι] (K : Matrix ι ι ℝ) (u h : ι → ℝ) :
    (K *ᵥ h) ⬝ᵥ u = h ⬝ᵥ (Kᵀ *ᵥ u) := by
  rw [dotProduct_comm (K *ᵥ h) u, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

lemma expand {ι : Type} [Fintype ι] (K H : Matrix ι ι ℝ) (hH : Hᵀ = H) (t : ℝ)
    (y a h : ι → ℝ) :
    cost K H t y (a + h) = cost K H t y a + ((K *ᵥ h) ⬝ᵥ (K *ᵥ h) + t * (h ⬝ᵥ H *ᵥ h)) +
      2 * (h ⬝ᵥ (Kᵀ *ᵥ (K *ᵥ a - y) + t • (H *ᵥ a))) := by
  have e : K *ᵥ (a + h) - y = (K *ᵥ a - y) + K *ᵥ h := by rw [mulVec_add]; abel
  have e1 : (K *ᵥ h) ⬝ᵥ (K *ᵥ a - y) = h ⬝ᵥ (Kᵀ *ᵥ (K *ᵥ a - y)) := adj K _ _
  have e2 : a ⬝ᵥ (H *ᵥ h) = h ⬝ᵥ (H *ᵥ a) := by
    rw [← sym H hH a h, dotProduct_comm]
  unfold cost
  rw [e, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, add_dotProduct,
    dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm ((K *ᵥ a - y)) (K *ᵥ h), e1, e2]
  ring

end ZetaAux

open Matrix OMA.S_mo_292843 in
theorem OMA.solution : type_of% @OMA.S_mo_292843.main := by
  intro ι _ _ K hK t ht A B
  have hKt : Kᵀ = K := by
    have := hK.isHermitian
    rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have hApos : A.PosDef := Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul ht)
  have hBpos : B.PosDef := by
    have h0 : (Kᵀ * K).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self K
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    exact Matrix.PosDef.posSemidef_add h0 (Matrix.PosDef.one.smul ht)
  have hAi : A⁻¹ * A = 1 :=
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hApos.isUnit)
  have hBi : B⁻¹ * B = 1 :=
    Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hBpos.isUnit)
  have hAi' : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hApos.isUnit)
  have hBi' : B * B⁻¹ = 1 :=
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hBpos.isUnit)
  have hAv : ∀ p : ι → ℝ, A *ᵥ p = K *ᵥ p + t • p := by
    intro p
    show (K + t • (1 : Matrix ι ι ℝ)) *ᵥ p = _
    rw [add_mulVec, smul_mulVec, one_mulVec]
  have hBv : ∀ p : ι → ℝ, B *ᵥ p = Kᵀ *ᵥ (K *ᵥ p) + t • p := by
    intro p
    show (Kᵀ * K + t • (1 : Matrix ι ι ℝ)) *ᵥ p = _
    rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_mulVec]
  have hnn1 : ∀ h : ι → ℝ, 0 ≤ (K *ᵥ h) ⬝ᵥ (K *ᵥ h) := fun h =>
    Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  have hnn2 : ∀ h : ι → ℝ, 0 ≤ h ⬝ᵥ (K *ᵥ h) := by
    intro h
    have := hK.dotProduct_mulVec_nonneg h
    simpa using this
  have hnn3 : ∀ h : ι → ℝ, 0 ≤ h ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ h) := fun h => by
    rw [one_mulVec]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  refine ⟨fun y x => ⟨?_, ?_⟩, fun v e he hv => ⟨?_, ?_⟩⟩
  · -- ridge in kernel form
    set a := A⁻¹ *ᵥ y with ha
    have hAa : A *ᵥ a = y := by rw [ha, mulVec_mulVec, hAi', one_mulVec]
    have hres : K *ᵥ a - y = -(t • a) := by
      have := hAv a
      rw [hAa] at this
      rw [this]; abel
    have hg : Kᵀ *ᵥ (K *ᵥ a - y) + t • (K *ᵥ a) = 0 := by
      rw [hres, hKt, mulVec_neg, mulVec_smul]; abel
    have hx := ZetaAux.expand K K hKt t y a (x - a)
    rw [add_sub_cancel, hg, dotProduct_zero] at hx
    rw [hx]
    have := hnn1 (x - a)
    have := hnn2 (x - a)
    nlinarith
  · set a := B⁻¹ *ᵥ (Kᵀ *ᵥ y) with ha
    have hBa : B *ᵥ a = Kᵀ *ᵥ y := by rw [ha, mulVec_mulVec, hBi', one_mulVec]
    have hg : Kᵀ *ᵥ (K *ᵥ a - y) + t • ((1 : Matrix ι ι ℝ) *ᵥ a) = 0 := by
      have := hBv a
      rw [hBa] at this
      rw [one_mulVec, mulVec_sub, this]; abel
    have hx := ZetaAux.expand K 1 transpose_one t y a (x - a)
    rw [add_sub_cancel, hg, dotProduct_zero] at hx
    rw [hx]
    have := hnn1 (x - a)
    have := hnn3 (x - a)
    nlinarith
  · have hApv : A *ᵥ v = (e + t) • v := by rw [hAv, hv, ← add_smul]
    have hpos : 0 < e + t := by linarith
    have h1 : A⁻¹ *ᵥ v = (e + t)⁻¹ • v := by
      have : A⁻¹ *ᵥ (A *ᵥ v) = v := by rw [mulVec_mulVec, hAi, one_mulVec]
      rw [hApv, mulVec_smul] at this
      rw [eq_comm, inv_smul_eq_iff₀ hpos.ne']
      exact this.symm
    rw [h1, mulVec_smul, hv, smul_smul]
    congr 1
    field_simp
  · have hKv : Kᵀ *ᵥ v = e • v := by rw [hKt, hv]
    have hBvv : B *ᵥ v = (e ^ 2 + t) • v := by
      rw [hBv, hv, mulVec_smul, hKv, smul_smul, ← add_smul]
      congr 1
      ring
    have hpos : 0 < e ^ 2 + t := by positivity
    have h1 : B⁻¹ *ᵥ v = (e ^ 2 + t)⁻¹ • v := by
      have : B⁻¹ *ᵥ (B *ᵥ v) = v := by rw [mulVec_mulVec, hBi, one_mulVec]
      rw [hBvv, mulVec_smul] at this
      rw [eq_comm, inv_smul_eq_iff₀ hpos.ne']
      exact this.symm
    rw [hKv, mulVec_smul, h1, mulVec_smul, mulVec_smul, hv, smul_smul, smul_smul]
    congr 1
    field_simp
