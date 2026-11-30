import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1

open ArithmeticFunction.sigma Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1.H1 := by
  intro L U T B hB hm
  have hsub : B ⊆ (range (U + 1)).biUnion
      (fun m => Icc (max L (m + T + 1)) (min U (m + ArithmeticFunction.sigma 0 m - 3))) := by
    intro n hn
    obtain ⟨m, hmU, h1, h2⟩ := hm n hn
    have hn' := mem_Icc.mp (hB hn)
    rw [mem_biUnion]
    refine ⟨m, mem_range.mpr (by omega), ?_⟩
    rw [mem_Icc]
    omega
  calc B.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro m _
      rw [Nat.card_Icc]
