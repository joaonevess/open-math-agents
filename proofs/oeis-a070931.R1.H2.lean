import OMAReductions.R_oeis_a070931_R1

theorem OMA.solution : OMA.R_oeis_a070931_R1.H2 := by
  intro t ht
  refine ⟨Nat.one_le_pow _ _ ht, ?_⟩
  have h1 : OMA.S_oeis_a070931.minCube (t ^ 6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold OMA.S_oeis_a070931.minCube
    apply Nat.sInf_le
    refine ⟨(t : ℤ) ^ 4, ?_⟩
    push_cast
    ring
  have h2 : OMA.S_oeis_a070931.minSquare (t ^ 6) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold OMA.S_oeis_a070931.minSquare
    apply Nat.sInf_le
    refine ⟨(t : ℤ) ^ 9, ?_⟩
    push_cast
    ring
  rw [h1, h2]
