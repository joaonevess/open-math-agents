import OMAStatements.S_mo_431352

theorem OMA.solution : type_of% @OMA.S_mo_431352.main := by
  intro R G M _ _ _ _ _ _ ρ _ B hBs hBl
  constructor
  · rintro ⟨A, hBA, hAs, hAl, hAt⟩
    have hU : B ∪ (A \ B) = A := Set.union_sdiff_cancel hBA
    have hAl' : LinearIndepOn R id (B ∪ (A \ B)) := by rw [hU]; exact hAl
    have hdj : Disjoint B (A \ B) := Set.disjoint_sdiff_right
    obtain ⟨_, hCl, hdis⟩ := (linearIndepOn_id_union_iff hdj).1 hAl'
    refine ⟨Submodule.span R (A \ B), A \ B, ⟨hdis, ?_⟩, ?_, hCl, rfl⟩
    · rw [codisjoint_iff, ← Submodule.span_union, hU]; exact hAt
    · intro g x hx
      refine ⟨hAs g x hx.1, fun hgx => hx.2 ?_⟩
      have := hBs g⁻¹ _ hgx
      simpa [← Module.End.mul_apply, ← map_mul] using this
  · rintro ⟨N, C, hcompl, hCs, hCl, hCspan⟩
    refine ⟨B ∪ C, Set.subset_union_left, ?_, ?_, ?_⟩
    · intro g x hx
      rcases hx with hx | hx
      · exact Or.inl (hBs g x hx)
      · exact Or.inr (hCs g x hx)
    · refine hBl.id_union hCl ?_
      rw [hCspan]; exact hcompl.disjoint
    · rw [Submodule.span_union, hCspan]; exact hcompl.sup_eq_top
