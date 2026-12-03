import OMAStatements.S_mo_16979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_16979.main) := by
  intro H
  open OMA.S_mo_16979 in
  have hhalf : HalfCond ({∅, {true}, {false}} : Set (Set Bool)) := by
    intro S
    have hle : S.ncard ≤ 2 := by
      have := Set.ncard_le_card S
      simpa using this
    by_cases ht : true ∈ S
    · refine ⟨{true}, by simp, ?_⟩
      have : ({true} : Set Bool) ∩ S = {true} := by
        ext b; simp; intro h; subst h; exact ht
      rw [this]; simpa using hle
    · by_cases hf : false ∈ S
      · refine ⟨{false}, by simp, ?_⟩
        have : ({false} : Set Bool) ∩ S = {false} := by
          ext b; simp; intro h; subst h; exact hf
        rw [this]; simpa using hle
      · refine ⟨∅, by simp, ?_⟩
        have : S = ∅ := by
          ext b; cases b <;> simp [ht, hf]
        subst this; simp
  obtain ⟨A, B, hU, hA, hB⟩ := H Unit Bool ({∅} : Set (Set Unit)) ({∅, {true}, {false}} : Set (Set Bool))
    (Or.inr hhalf)
  have hBempty : ∀ p : Unit × Bool, p ∉ B := by
    intro ⟨x, y⟩ hp
    have h := hB y
    have : ({x | (x, y) ∈ B} : Set Unit) = ∅ := by simpa using h
    have hx : x ∈ ({x | (x, y) ∈ B} : Set Unit) := hp
    rw [this] at hx
    exact hx
  have hAall : ∀ y : Bool, ((), y) ∈ A := by
    intro y
    have : ((), y) ∈ A ∪ B := by rw [hU]; trivial
    rcases this with h | h
    · exact h
    · exact absurd h (hBempty _)
  have h := hA ()
  have hu : ({y | ((), y) ∈ A} : Set Bool) = Set.univ := by
    ext y; simp [hAall y]
  rw [hu] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h
  · have : true ∈ (∅ : Set Bool) := by rw [← h]; trivial
    exact this
  · have : false ∈ ({true} : Set Bool) := by rw [← h]; trivial
    simp at this
  · have : true ∈ ({false} : Set Bool) := by rw [← h]; trivial
    simp at this
