import OMAStatements.S_mo_390751
import Mathlib

namespace ZetaAux390751

open EuclideanGeometry

theorem comm_iff_map {n : ℕ} (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) [Nonempty s]
    (g : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (∀ p, g (reflection s p) = reflection s (g p)) ↔
      s.map g.toAffineEquiv.toAffineMap = s := by
  constructor
  · intro h
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 : reflection s p = p := (reflection_eq_self_iff p).mpr hp
      have h2 : reflection s (g p) = g p := by rw [← h p, h1]
      exact (reflection_eq_self_iff _).mp h2
    · intro hq
      refine ⟨g.symm q, ?_, by simp⟩
      have h1 : reflection s q = q := (reflection_eq_self_iff q).mpr hq
      have h2 : reflection s (g.symm q) = g.symm q := by
        apply g.injective
        rw [h, g.apply_symm_apply, h1]
      exact (reflection_eq_self_iff _).mp h2
  · intro h p
    have h1 := reflection_map s g.toAffineIsometry p
    have hs : s.map g.toAffineIsometry.toAffineMap = s := h
    have h2 := eq_reflection_of_eq_subspace hs (g p)
    calc g (reflection s p) = g.toAffineIsometry (reflection s p) := rfl
      _ = reflection (s.map g.toAffineIsometry.toAffineMap) (g.toAffineIsometry p) := h1.symm
      _ = reflection s (g p) := h2

end ZetaAux390751

theorem OMA.solution : type_of% @OMA.S_mo_390751.main := by
  intro n s _
  let r : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) := EuclideanGeometry.reflection s
  have hrr : r * r = 1 := by
    refine DFunLike.ext _ _ (fun p => ?_)
    exact EuclideanGeometry.reflection_reflection s p
  have hri : r⁻¹ = r := inv_eq_of_mul_eq_one_right hrr
  refine ⟨MulAut.conj r, ?_, ?_⟩
  · intro g
    show r * (r * g * r⁻¹) * r⁻¹ = g
    rw [hri]
    calc r * (r * g * r) * r = (r * r) * g * (r * r) := by simp only [mul_assoc]
      _ = g := by rw [hrr]; simp
  · intro g
    rw [← ZetaAux390751.comm_iff_map]
    show r * g * r⁻¹ = g ↔ _
    rw [hri]
    constructor
    · intro h p
      have := congrArg (fun e => e (r p)) h
      simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply] at this
      have h3 : r (r p) = p := EuclideanGeometry.reflection_reflection s p
      rw [h3] at this
      exact this.symm
    · intro h
      refine DFunLike.ext _ _ (fun p => ?_)
      simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply]
      rw [h]
      exact EuclideanGeometry.reflection_reflection s (g p)

