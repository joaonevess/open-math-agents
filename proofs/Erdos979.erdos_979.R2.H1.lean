import OMAReductions.R_Erdos979_erdos_979_R2

theorem OMA.solution : OMA.R_Erdos979_erdos_979_R2.H1 := by
  intro h k hk
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine le_antisymm le_top (le_iInf fun N => ?_)
  refine top_le_iff.mpr (ENat.eq_top_iff_forall_ge.mpr fun M => ?_)
  obtain ⟨n, hn, S, hS, hSP⟩ := h k hk M N
  refine le_iSup₂_of_le n hn ?_
  have hsub : ((S : Set (Multiset ℕ))) ⊆ Erdos979.solutionSet n k := fun P hP => hSP P hP
  calc (M : ℕ∞) = ((S : Set (Multiset ℕ))).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hS]
    _ ≤ (Erdos979.solutionSet n k).encard := Set.encard_le_encard hsub
