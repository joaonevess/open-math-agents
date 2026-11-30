import OMAReductions.R_Erdos340_erdos_340_variants_cofinite_sub_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1.H1 := by
  rintro ⟨N₀, hN⟩
  rw [Filter.eventually_cofinite]
  apply (Set.finite_lt_nat N₀).subset
  intro n hn
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra h
  push_neg at h
  apply hn
  obtain ⟨i, d, _, hid⟩ := hN n h
  rw [Set.mem_sub]
  exact ⟨_, ⟨i + d, rfl⟩, _, ⟨i, rfl⟩, by rw [hid]; simp⟩
