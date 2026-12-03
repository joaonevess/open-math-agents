import OMAStatements.S_mo_244317

theorem OMA.solution : type_of% @OMA.S_mo_244317.main := by
  intro p y hp h8 hr a
  have : Fact p.Prime := ⟨hp⟩
  have hp4 : p % 4 = 1 := by omega
  induction a using Nat.recOnMul with
  | zero => intro _; exact ⟨0, by simp⟩
  | one => intro _; exact ⟨1, by simp⟩
  | prime q hq =>
    intro hqy
    by_cases h2 : q = 2
    · subst h2
      have h := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inl h8)
      simpa using h
    · have : Fact q.Prime := ⟨hq⟩
      have h1 := hr q hq h2 hqy
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 h2]
      have h3 : (p : ZMod q) = 1 := by
        rw [← ZMod.natCast_mod p q, h1]
        simp
      rw [h3]
      exact ⟨1, by simp⟩
  | mul a b iha ihb =>
    intro hab
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, by simp⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨0, by simp⟩
    have h1 : a < y := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) hab
    have h2 : b < y := lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha) hab
    push_cast
    exact (iha h1).mul (ihb h2)
