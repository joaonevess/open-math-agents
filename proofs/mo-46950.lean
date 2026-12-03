import OMAStatements.S_mo_46950

namespace ZetaAux
open scoped TensorProduct

theorem part1 (R G H : Type) [Ring R] [Group G] [Group H] :
    Nonempty (MonoidAlgebra R (G × H) ≃+* MonoidAlgebra (MonoidAlgebra R G) H) :=
  ⟨(MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.prodComm (M := G) (N := H))).trans
    MonoidAlgebra.curryRingEquiv⟩

theorem part2 (R G H : Type) [CommRing R] [Group G] [Group H] :
    Nonempty (MonoidAlgebra R (G × H) ≃ₐ[R]
        TensorProduct R (MonoidAlgebra R G) (MonoidAlgebra R H)) := by
  have h_mul : ∀ (x₁ x₂ : MonoidAlgebra R G) (y₁ y₂ : MonoidAlgebra R H),
      MonoidAlgebra.tensorEquiv R ((x₁ * x₂) ⊗ₜ[R] (y₁ * y₂)) =
        MonoidAlgebra.tensorEquiv R (x₁ ⊗ₜ[R] y₁) * MonoidAlgebra.tensorEquiv R (x₂ ⊗ₜ[R] y₂) := by
    intro x₁ x₂ y₁ y₂
    induction x₁ using MonoidAlgebra.induction_on with
    | add a b ha hb => simp_all [add_mul, TensorProduct.add_tmul]
    | smul r a ha => simp_all [smul_mul_assoc, ← TensorProduct.smul_tmul']
    | of g₁ =>
      induction x₂ using MonoidAlgebra.induction_on with
      | add a b ha hb => simp_all [mul_add, TensorProduct.add_tmul]
      | smul r a ha => simp_all [mul_smul_comm, ← TensorProduct.smul_tmul']
      | of g₂ =>
        induction y₁ using MonoidAlgebra.induction_on with
        | add a b ha hb => simp_all [add_mul, TensorProduct.tmul_add, mul_add]
        | smul r a ha => simp_all [smul_mul_assoc, TensorProduct.tmul_smul, mul_smul_comm]
        | of h₁ =>
          induction y₂ using MonoidAlgebra.induction_on with
          | add a b ha hb => simp_all [mul_add, TensorProduct.tmul_add]
          | smul r a ha => simp_all [mul_smul_comm, TensorProduct.tmul_smul]
          | of h₂ =>
            simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
  have h_one : MonoidAlgebra.tensorEquiv R ((1 : MonoidAlgebra R G) ⊗ₜ[R] (1 : MonoidAlgebra R H)) = 1 := by
    simp [MonoidAlgebra.one_def]
    rfl
  exact ⟨(Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (MonoidAlgebra.tensorEquiv R) h_mul h_one).symm⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_46950.main :=
  ⟨fun R G H _ _ _ => ZetaAux.part1 R G H, fun R G H _ _ _ => ZetaAux.part2 R G H⟩
