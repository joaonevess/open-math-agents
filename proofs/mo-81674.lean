import OMAStatements.S_mo_81674

theorem ZetaAux.forces_dec : ∀ (n : ℕ) (m : ℕ) (R : Finset (OMA.S_mo_81674.Square n)), R.card = m →
    ∀ p : OMA.S_mo_81674.Line, OMA.S_mo_81674.Forces true R p ∨ OMA.S_mo_81674.Forces false R p := by
  intro n m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro R hR p
    classical
    by_cases hfalse : OMA.S_mo_81674.Forces false R p
    · exact Or.inr hfalse
    · left
      by_contra htrue
      apply hfalse
      apply OMA.S_mo_81674.Forces.reply
      intro s hs hcut next hnext
      have hcard : (R.erase s).card < m := by
        rw [Finset.card_erase_of_mem hs]
        have : 0 < R.card := Finset.card_pos.mpr ⟨s, hs⟩
        omega
      rcases ih _ hcard (R.erase s) rfl next with h | h
      · exact h
      · exact absurd (OMA.S_mo_81674.Forces.move hs hcut hnext h) htrue

theorem OMA.solution : type_of% @OMA.S_mo_81674.main := by
  intro n grid
  classical
  by_cases h : ∃ first : OMA.S_mo_81674.Line, OMA.S_mo_81674.Legal first grid ∧ OMA.S_mo_81674.Forces false grid first
  · exact Or.inl h
  · right
    intro first hfirst
    rcases ZetaAux.forces_dec n _ grid rfl first with h1 | h1
    · exact h1
    · exact absurd ⟨first, hfirst, h1⟩ h
