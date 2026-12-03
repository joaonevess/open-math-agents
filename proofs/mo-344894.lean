import OMAStatements.S_mo_344894

open OMA.S_mo_344894

theorem OMA.solution : type_of% @OMA.S_mo_344894.main := by
  intro R M _ _ _ n P hP hdiv T
  have key : ∀ i, ∃ S : M, T i = P.det • S := fun i => hdiv _ hP (T i)
  choose S' hS' using key
  refine ⟨fun i => ∑ j, P.adjugate i j • S' j, ?_⟩
  funext i
  have h1 : matVecMul P (fun i => ∑ j, P.adjugate i j • S' j) i
      = ∑ k, (P * P.adjugate) i k • S' k := by
    simp only [matVecMul, Finset.smul_sum, Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
  rw [h1, Matrix.mul_adjugate, hS' i]
  simp [Matrix.smul_apply, Matrix.one_apply]
