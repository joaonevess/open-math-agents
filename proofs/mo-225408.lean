import OMAStatements.S_mo_225408

theorem OMA.solution : type_of% @OMA.S_mo_225408.main := by
  intro R A B _ _ _ _ _ _ _ _ _ f
  constructor
  · intro hf S hS ⟨g, hg⟩
    have hsub : Set.range f ⊆ (S : Set B) := by
      rintro _ ⟨a, rfl⟩
      rw [← hg]
      exact (g a).2
    have : closure (Set.range f) ⊆ (S : Set B) := closure_minimal hsub hS
    rw [hf.closure_eq] at this
    rw [eq_top_iff]
    intro x _
    exact this (Set.mem_univ x)
  · intro h
    let S : Subalgebra R B := (f.toAlgHom.range).topologicalClosure
    have hmem : ∀ a, f a ∈ S := fun a => subset_closure ⟨a, rfl⟩
    let g : A →A[R] S :=
      { toAlgHom := f.toAlgHom.codRestrict S hmem
        cont := f.continuous.subtype_mk _ }
    have hS : S = ⊤ := h S isClosed_closure ⟨g, by ext; rfl⟩
    have : closure (Set.range f) = Set.univ := by
      have h2 : (S : Set B) = Set.univ := by rw [hS]; rfl
      exact h2
    exact dense_iff_closure_eq.mpr this
