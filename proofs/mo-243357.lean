import OMAStatements.S_mo_243357

open OMA.S_mo_243357

theorem OMA.solution : type_of% @OMA.S_mo_243357.main := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  have hm : (0 : ℤ) ≤ (a.natAbs : ℤ) := by positivity
  have ha : a ≤ (a.natAbs : ℤ) := Int.le_natAbs
  obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = 7 * (a.natAbs : ℤ) + 1 := ⟨_, rfl⟩
  have hy : (0 : ℤ) < 7 * m := by omega
  refine ⟨F 1 (7 * m), ⟨⟨1, 7 * m, isCoprime_one_left, rfl⟩, ⟨7, m, ?_, ?_⟩⟩, ?_⟩
  · exact ⟨-(a.natAbs : ℤ), 1, by rw [hmdef]; ring⟩
  · unfold G F; ring
  · unfold F
    have h2 := pow_pos hy 2
    have h3 := pow_pos hy 3
    have h4 := pow_pos hy 4
    nlinarith
