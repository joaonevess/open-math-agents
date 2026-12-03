import OMAStatements.S_mo_487411

theorem OMA.solution : type_of% @OMA.S_mo_487411.main := by
  intro E T _ _ _ h
  refine ⟨{ toFun := fun e => e • (1 : T), map_one' := one_smul E (1 : T),
            map_mul' := ?_ }, fun e => rfl, ?_⟩
  · intro e f
    have := h e f 1 1
    simpa using this.symm
  · rintro _ ⟨e, rfl⟩
    change e • (1 : T) ∈ Subgroup.center T
    rw [Subgroup.mem_center_iff]
    intro t
    have h1 := h 1 e t 1
    have h2 := h e 1 1 t
    simp at h1 h2
    rw [h1, h2]
