import OMAStatements.S_mo_452689

theorem OMA.solution : type_of% @OMA.S_mo_452689.main := by
  intro H E _ _ _ _ _ _ J hJ
  refine ⟨(ContinuousLinearMap.adjoint J).comp J, -(ContinuousLinearMap.adjoint J), ?_, ?_, ?_, ?_⟩
  · exact hJ.clm_comp (ContinuousLinearMap.adjoint J)
  · intro φ ψ
    simp [ContinuousLinearMap.adjoint_inner_left]
  · intro e ψ
    simp [ContinuousLinearMap.adjoint_inner_left]
  · intro h φ hφ
    refine ext_inner_right ℝ (fun ψ => ?_)
    simp only [ContinuousLinearMap.coe_comp, Function.comp, neg_apply,
      inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
    rw [hφ ψ, inner_sub_left]
    ring
