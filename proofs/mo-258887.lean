import OMAStatements.S_mo_258887

namespace A5Aux

open IntermediateField

theorem finrank_adjoin_le (K : Type*) (E : Type*) [Field K] [Field E] [Algebra K E]
    (s : Finset E) :
    Module.finrank K (adjoin K (s : Set E)) ≤
      ∏ x ∈ s, Module.finrank K (adjoin K ({x} : Set E)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.finrank_bot]; simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.coe_insert, Set.insert_eq, adjoin_union]
    refine le_trans (IntermediateField.finrank_sup_le _ _) ?_
    exact Nat.mul_le_mul_left _ ih

end A5Aux

open OMA.S_mo_258887

theorem OMA.solution : type_of% @OMA.S_mo_258887.main := by
  intro K E _ _ _ _ _
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  have hmem : Module.finrank K E ∈ {d : ℕ | ∃ s : Finset E,
      IntermediateField.adjoin K (s : Set E) = ⊤ ∧ d = generatorCost K E s} := by
    refine ⟨{α}, by simpa using hα, ?_⟩
    simp only [generatorCost, Finset.prod_singleton]
    rw [hα]
    exact (IntermediateField.finrank_top' (F := K) (E := E)).symm
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    rintro d ⟨s, hs, rfl⟩
    have h := A5Aux.finrank_adjoin_le K E s
    rw [hs] at h
    simpa [generatorCost] using h

