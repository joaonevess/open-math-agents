import OMAStatements.S_mo_448993

open OMA.S_mo_448993

namespace ZetaAux448

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma not_module : IsEmpty (Module Aᵐᵒᵖ K) := by
  refine ⟨fun hM => ?_⟩
  let c : Aᵐᵒᵖ → K := fun r => r • (1 : K)
  have hc : ∀ r s : Aᵐᵒᵖ, c (r * s) = c r * c s := by
    intro r s
    show (r * s) • (1 : K) = (r • (1 : K)) * (s • (1 : K))
    rw [mul_smul]
    rcases zmod2_cases (s • (1 : K)) with h | h
    · rw [h, smul_zero, mul_zero]
    · rw [h, mul_one]
  let E11 : A := Matrix.of ![![1, 0], ![0, 0]]
  let E12 : A := Matrix.of ![![0, 1], ![0, 0]]
  let E21 : A := Matrix.of ![![0, 0], ![1, 0]]
  let E22 : A := Matrix.of ![![0, 0], ![0, 1]]
  have h1 : (1 : Aᵐᵒᵖ) = MulOpposite.op E11 + MulOpposite.op E22 := by
    rw [← MulOpposite.op_add, ← MulOpposite.op_one]
    congr 1
    decide +revert
  have h11 : MulOpposite.op E11 = MulOpposite.op E21 * MulOpposite.op E12 := by
    rw [← MulOpposite.op_mul]; congr 1; decide +revert
  have h22 : MulOpposite.op E22 = MulOpposite.op E12 * MulOpposite.op E21 := by
    rw [← MulOpposite.op_mul]; congr 1; decide +revert
  have e1 : c 1 = 1 := one_smul _ _
  have e2 : c 1 = c (MulOpposite.op E11) + c (MulOpposite.op E22) := by
    show (1 : Aᵐᵒᵖ) • (1 : K) = _
    rw [h1, add_smul]
  have e3 : c (MulOpposite.op E11) = c (MulOpposite.op E22) := by
    rw [h11, h22, hc, hc, mul_comm]
  rw [e1, e3] at e2
  rcases zmod2_cases (c (MulOpposite.op E22)) with h | h <;> rw [h] at e2 <;> revert e2 <;> decide

end ZetaAux448

theorem OMA.solution : type_of% @OMA.S_mo_448993.main :=
  ⟨0, fun x y => by simp, ZetaAux448.not_module⟩
