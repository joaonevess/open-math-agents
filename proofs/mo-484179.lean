import OMAStatements.S_mo_484179

theorem OMA.solution : type_of% @OMA.S_mo_484179.main := by
  intro X tX
  refine ⟨TopologicalSpace.vietoris X, rfl, ?_, ?_⟩
  · intro Y tY f hf
    exact hf.image_vietoris
  · intro u hu K hK
    subst hu
    exact hK.nhds_hausdorff_eq_nhds_vietoris
