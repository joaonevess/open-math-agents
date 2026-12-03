import OMAStatements.S_mo_269372

open TensorProduct WithConv

namespace ZetaAux

open TensorProduct WithConv

theorem key {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (f g : Module.Dual k H)
    (z : H ⊗[k] H) :
    LinearMap.mul' k k (TensorProduct.map f g z) =
      g ((TensorProduct.lid k H) (TensorProduct.map f LinearMap.id z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add a b ha hb => simp [ha, hb]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  constructor
  · unfold OMA.S_mo_269372.dualCoaction
    rw [LinearEquiv.symm_apply_eq, LinearMap.ext_iff]
    simp [dualTensorHom_apply]
  · constructor
    · intro h g
      ext x
      have e1 : (toConv f * toConv g).ofConv x =
          g (OMA.S_mo_269372.regularComponent k H f x) := by
        show LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul x)) = _
        exact ZetaAux.key f g _
      have e2 : (g 1 • toConv f).ofConv x = g 1 * f x := rfl
      rw [e1, e2, h x, map_smul, smul_eq_mul, mul_comm]
    · intro h x
      have h1 : ∀ g : Module.Dual k H, g (OMA.S_mo_269372.regularComponent k H f x - f x • (1 : H)) = 0 := by
        intro g
        have := congrArg (fun F => F x) (h g)
        have e1 : (toConv f * toConv g).ofConv x =
            g (OMA.S_mo_269372.regularComponent k H f x) := by
          show LinearMap.mul' k k (TensorProduct.map f g (Coalgebra.comul x)) = _
          exact ZetaAux.key f g _
        have e2 : (g 1 • toConv f).ofConv x = g 1 * f x := rfl
        simp only [e1, e2] at this
        rw [map_sub, map_smul, smul_eq_mul, this, mul_comm, sub_self]
      exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 h1)
