import OMAStatements.S_mo_39936

theorem OMA.solution : type_of% @OMA.S_mo_39936.main := by
  intro C _ E IsLine p q h
  obtain ⟨e, he⟩ := h
  refine ⟨e, he, ?_⟩
  intro e' he'
  have : e'.hom = e.hom := by
    have := p.epi
    exact (CategoryTheory.cancel_epi p.quotient).1 (by rw [he', he])
  exact CategoryTheory.Iso.ext this
