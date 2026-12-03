import OMAStatements.S_mo_286429
import Mathlib

open scoped TensorProduct
open OMA.S_mo_286429 in
theorem OMA.solution : type_of% @OMA.S_mo_286429.main := by
  intro h
  let R : RingCat.{0} := RingCat.of ℤ
  have hbal : balancing (RingHom.id R) = ⊥ := by
    unfold balancing
    rw [Submodule.span_eq_bot]
    rintro x ⟨s, rfl⟩
    show TensorProduct.tmul ℤ (s : ℤ) (1 : ℤᵐᵒᵖ) - TensorProduct.tmul ℤ (1 : ℤ) (MulOpposite.op (s : ℤ)) = 0
    rw [sub_eq_zero]
    have e1 : (s : ℤ) ⊗ₜ[ℤ] (1 : ℤᵐᵒᵖ) = (s • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ℤᵐᵒᵖ) := by simp
    rw [e1, TensorProduct.smul_tmul]
    congr 1
    apply MulOpposite.unop_injective
    simp
  have : Nontrivial (Enveloping R) := (TensorProduct.lid ℤ ℤᵐᵒᵖ).toEquiv.nontrivial
  obtain ⟨T, p, ε, hu⟩ := h R (Enveloping R ⧸ balancing (RingHom.id R))
  obtain ⟨h1, -, hid⟩ := (hu R (RingHom.id R) LinearMap.id).exists
  obtain ⟨h0, -, hzero⟩ := (hu R (RingHom.id R) 0).exists
  have h2 : (1 : Enveloping R) ∈ balancing (RingHom.id R) := by
    have := (hid 1).symm.trans (hzero 1)
    exact (Submodule.Quotient.mk_eq_zero _).1 (by simpa using this)
  rw [hbal, Submodule.mem_bot] at h2
  exact one_ne_zero h2
