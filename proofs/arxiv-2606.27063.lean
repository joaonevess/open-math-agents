import OMAStatements.S_arxiv_2606_27063

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_27063.main := by
  intro k _ r hr
  have key : ∀ g : k →ₗ[k] k, g = (g 1) • LinearMap.id := fun g => by
    ext
    simp
  constructor
  · intro l f₁ f₂ f₃ h
    obtain ⟨hα, hβ⟩ := h
    have h1 := hα l
    have h2 := hβ l
    simp [OMA.S_arxiv_2606_27063.X] at h1 h2
    refine ⟨f₁ 1, key f₁, ?_, ?_⟩
    · rw [h1]; exact key f₁ ▸ rfl
    · rw [h2, h1]; exact key f₁ ▸ rfl
  · intro l m hlm f₁ f₂ f₃ h
    obtain ⟨hα, hβ⟩ := h
    have h1 := hα l
    have h2 := hα m
    have h3 := hβ l
    simp [OMA.S_arxiv_2606_27063.X, hlm, hlm.symm] at h1 h2 h3
    exact ⟨h2.symm, h1, h3⟩
