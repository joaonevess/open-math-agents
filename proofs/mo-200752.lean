import OMAStatements.S_mo_200752


namespace ZA200752
open TensorProduct

lemma key {K Y U : Type} [Field K] [AddCommGroup Y] [Module K Y] [AddCommGroup U] [Module K U]
    (z : Y ⊗[K] U) (g : Module.Dual K U) :
    TensorProduct.rid K Y (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (z ⊗ₜ[K] g))) =
    TensorProduct.rid K Y (TensorProduct.map LinearMap.id g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp [contractRight_apply]
  | add z1 z2 h1 h2 => simp [add_tmul, h1, h2]

lemma sum_eq_id {K U ι : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [Fintype ι] (b : Module.Basis ι K U) :
    (dualTensorHomEquiv K U U) ((TensorProduct.comm K U (Module.Dual K U))
      (∑ i, b i ⊗ₜ[K] b.coord i)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp [map_sum, Module.Basis.coord_apply, Module.Basis.sum_repr]

lemma coev_eq {K U ι : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [Fintype ι] (b : Module.Basis ι K U) :
    coevaluation K U 1 = ∑ i, b i ⊗ₜ[K] b.coord i := by
  rw [coevaluation_apply_one]
  apply (TensorProduct.comm K U (Module.Dual K U)).injective
  apply (dualTensorHomEquiv K U U).injective
  rw [sum_eq_id (Module.Basis.ofVectorSpace K U), sum_eq_id b]

end ZA200752

open ZA200752 in
theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [coev_eq b]
  rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
  exact key (f (x ⊗ₜ[K] b i)) (b.coord i)
