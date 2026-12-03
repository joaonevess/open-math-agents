import OMAStatements.S_mo_391426

theorem OMA.solution : type_of% @OMA.S_mo_391426.main := by
  intro n k E
  refine ⟨?_, ?_, ?_⟩
  · intro S
    unfold OMA.S_mo_391426.enumerate
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [h2.symm] at h3
        exact Finset.card_image_iff.mp (by rw [h3, h2])
      · exact Finset.card_image_iff.mp (by rw [h4, h2])
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, ?_, ?_⟩
      · rw [Finset.card_image_of_injOn h3, h2]
      · rw [Finset.card_image_of_injOn h4, h2]
  · exact Finset.card_powersetCard k E
  · rw [Finset.card_powersetCard]
    calc E.card.choose k ≤ (n * n).choose k := by
          apply Nat.choose_le_choose
          calc E.card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ E
            _ = n * n := by simp
      _ ≤ (n * n) ^ k := Nat.choose_le_pow _ _
      _ = n ^ (2 * k) := by rw [pow_mul, sq]
