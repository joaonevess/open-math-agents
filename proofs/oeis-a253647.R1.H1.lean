import OMAReductions.R_oeis_a253647_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a253647_R1.H1 := by
  intro n hn
  obtain ⟨m, rfl⟩ := hn
  have h16 : m ^ 4 % 16 = 0 ∨ m ^ 4 % 16 = 1 := by
    have hlt : m % 16 < 16 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    interval_cases (m % 16) <;> simp
  have key : (5 * m) ^ 4 % 10000 = 625 * (m ^ 4 % 16) := by
    rw [mul_pow, show (5 : ℕ) ^ 4 = 625 by norm_num, show (10000 : ℕ) = 625 * 16 by norm_num,
      Nat.mul_mod_mul_left]
  rw [key]
  rcases h16 with h | h <;> rw [h] <;> simp
