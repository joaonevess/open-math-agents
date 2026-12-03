import OMAStatements.S_mo_129824

theorem OMA.solution : type_of% @OMA.S_mo_129824.main := by
  intro R _ S T hS hT n₀ n₁ n₁' n₂ h₁ h₂ h₁' h₂' x
  simp only [CategoryTheory.Abelian.Ext.postcomp, CategoryTheory.Abelian.Ext.precomp,
    AddMonoidHom.flip_apply, CategoryTheory.Abelian.Ext.bilinearComp_apply_apply]
  exact CategoryTheory.Abelian.Ext.comp_assoc hS.extClass x hT.extClass h₁ h₁' (by omega)
