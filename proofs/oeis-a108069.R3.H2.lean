import OMAReductions.R_oeis_a108069_R3

namespace A5Fact

theorem le_six {i j : ℕ} (h : Nat.factorial i * Nat.factorial j = 720) : i ≤ 6 := by
  by_contra hc
  have h1 : Nat.factorial 7 ≤ Nat.factorial i := Nat.factorial_le (by omega)
  have h2 : Nat.factorial i ≤ Nat.factorial i * Nat.factorial j :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos j)
  have h7 : Nat.factorial 7 = 5040 := by decide
  omega

end A5Fact

theorem OMA.solution : OMA.R_oeis_a108069_R3.H2 := by
  refine ⟨720, ?_⟩
  unfold OMA.S_oeis_a108069.a
  have hs : (Finset.Icc 1 720 ×ˢ Finset.Icc 1 720).filter
      (fun p : ℕ × ℕ => Nat.factorial p.1 * Nat.factorial p.2 = 720) =
      {(1, 6), (6, 1), (3, 5), (5, 3)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hi1, -⟩, hj1, -⟩, h⟩
      have hi := A5Fact.le_six h
      have hj := A5Fact.le_six (by rw [Nat.mul_comm]; exact h)
      revert h
      interval_cases i <;> interval_cases j <;> decide
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  rw [hs]
  rfl
