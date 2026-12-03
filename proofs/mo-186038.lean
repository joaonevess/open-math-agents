import OMAStatements.S_mo_186038

theorem OMA.solution : type_of% @OMA.S_mo_186038.main := by
  refine ⟨fun x => x.Finite, ?_, ?_⟩
  · intro block x y hxy hb
    apply propext
    constructor
    · intro hx
      apply (hx.union block.finite_toSet).subset
      intro n hn
      by_cases h : n ∈ block
      · exact Or.inr h
      · exact Or.inl ((hb n h).2 hn)
    · intro hy
      exact hy.subset hxy
  · intro h
    have h2 : (∅ : Set ℕ).Finite = (Set.univ : Set ℕ).Finite := h ∅ Set.univ (Set.empty_subset _)
    have hf : (Set.univ : Set ℕ).Finite := by
      rw [← h2]
      exact Set.finite_empty
    exact Set.infinite_univ hf
