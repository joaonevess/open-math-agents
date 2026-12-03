import OMAStatements.S_mo_96420

theorem OMA.solution : type_of% @OMA.S_mo_96420.main := by
  refine ⟨ENNReal, inferInstance, inferInstance, ?_⟩
  refine ⟨_root_.bot_eq_zero.symm, zero_ne_one, ?_, ?_, ?_⟩
  · intro S hS
    have hne : S.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      subst h
      simp at hS
    obtain ⟨b, hb⟩ := hne
    exact ⟨b, hb, le_top⟩
  · intro a b ha hb S hS
    obtain ⟨c₁, h₁, hc₁⟩ := ha S hS
    obtain ⟨c₂, h₂, hc₂⟩ := hb S hS
    rcases le_total c₁ c₂ with h | h
    · exact ⟨c₁, h₁, le_inf hc₁ (h.trans hc₂)⟩
    · exact ⟨c₂, h₂, le_inf (h.trans hc₁) hc₂⟩
  · intro a S
    constructor
    · rw [sInf_eq_iInf', ENNReal.add_iInf, iInf_subtype']
    · exact ENNReal.mul_sSup
