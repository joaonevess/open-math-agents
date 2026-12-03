import OMAStatements.S_oeis_a131397

theorem OMA.solution : type_of% @OMA.S_oeis_a131397.main := by
  intro d h0 hb
  ext n
  show d n < 0 ↔ n ∈ Set.Ioi 0 ∧ ¬ 0 < d n
  rw [Set.mem_Ioi]
  constructor
  · intro h
    refine ⟨?_, not_lt.2 h.le⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · omega
    · exact hn
  · rintro ⟨hn, hp⟩
    have hne : d n ≠ 0 := fun h => by
      have := hb.1 (h.trans h0.symm)
      omega
    omega
