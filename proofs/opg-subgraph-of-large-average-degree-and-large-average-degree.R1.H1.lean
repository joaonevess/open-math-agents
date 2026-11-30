import OMAReductions.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1

theorem OMA.solution :
    OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1 := by
  unfold OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1.H1
  intro h g k hg hk
  obtain ⟨d, hd⟩ := h g k hg hk
  refine ⟨d, fun V _ G hG => ?_⟩
  have hG' : d * Fintype.card V ≤ 2 * G.edgeSet.ncard := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
    · rw [hV]
      simp
    · have hV' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hV
      rw [le_div_iff₀ hV'] at hG
      exact_mod_cast hG
  obtain ⟨H, hne, hk', hgir⟩ := hd V G hG'
  refine ⟨H, hne, ?_, hgir⟩
  have hpos : 0 < H.verts.ncard := (Set.ncard_pos (Set.toFinite _)).2 hne
  have hpos' : (0 : ℝ) < H.verts.ncard := by exact_mod_cast hpos
  rw [le_div_iff₀ hpos']
  exact_mod_cast hk'
