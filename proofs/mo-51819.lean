import OMAStatements.S_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ r h
    have key : ∀ y z : L, y ≤ z := fun y z =>
      le_trans le_sup_right ((h (r y z) y z).2 le_rfl)
    exact ⟨fun a b => le_antisymm (key a b) (key b a)⟩
  · exact ⟨fun y z => (y → z), fun x y z =>
      Iff.intro (fun h hx hy => h ⟨hx, hy⟩) (fun h hxy => h hxy.1 hxy.2)⟩
  · rintro ⟨r, h⟩
    have := (h (r 5 5 + 1) 5 5).1 (min_le_right _ _)
    omega
