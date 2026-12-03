import OMAStatements.S_mo_452244

theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  refine ⟨⟨ρ.comp r, ?_, ?_⟩, ⟨Representation.tprod (ρ.comp r) (Representation.dual (ρ.comp t)), ?_⟩⟩
  · intro g
    rfl
  · intro hr h
    have : r (h : G) = h := hr h
    show LinearMap.trace ℂ V (ρ (r (h : G))) = LinearMap.trace ℂ V (ρ h)
    rw [this]
  · intro g
    rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual]
    simp only [Representation.character, MonoidHom.comp_apply, map_inv]
