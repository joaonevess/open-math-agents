import OMAStatements.S_oeis_a341920

namespace ZetaAux

lemma rel (n : ℕ) :
    Nat.choose (3 * (n + 1)) (n + 1) * ((2 * n + 2) * (2 * n + 1)) =
      3 * (3 * n + 2) * (3 * n + 1) * Nat.choose (3 * n) n := by
  have h1 : Nat.choose (3 * n) n * (3 * n + 1) = Nat.choose (3 * n + 1) n * (2 * n + 1) := by
    rw [Nat.choose_mul_succ_eq]
    congr 1
    omega
  have h2 : Nat.choose (3 * n + 1) n * (3 * n + 2) = Nat.choose (3 * n + 2) n * (2 * n + 2) := by
    rw [Nat.choose_mul_succ_eq]
    congr 1
    omega
  have h3 : (3 * n + 2 + 1) * Nat.choose (3 * n + 2) n =
      Nat.choose (3 * n + 2 + 1) (n + 1) * (n + 1) := Nat.add_one_mul_choose_eq (3 * n + 2) n
  have e : 3 * (n + 1) = 3 * n + 2 + 1 := by ring
  rw [e]
  have hW : Nat.choose (3 * n + 2 + 1) (n + 1) = 3 * Nat.choose (3 * n + 2) n := by
    have : (3 * Nat.choose (3 * n + 2) n) * (n + 1) = Nat.choose (3 * n + 2 + 1) (n + 1) * (n + 1) := by
      rw [← h3]; ring
    exact (Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) this).symm
  rw [hW]
  calc 3 * Nat.choose (3 * n + 2) n * ((2 * n + 2) * (2 * n + 1))
      = 3 * (Nat.choose (3 * n + 2) n * (2 * n + 2)) * (2 * n + 1) := by ring
    _ = 3 * (Nat.choose (3 * n + 1) n * (3 * n + 2)) * (2 * n + 1) := by rw [h2]
    _ = 3 * (3 * n + 2) * (Nat.choose (3 * n + 1) n * (2 * n + 1)) := by ring
    _ = 3 * (3 * n + 2) * (Nat.choose (3 * n) n * (3 * n + 1)) := by rw [h1]
    _ = 3 * (3 * n + 2) * (3 * n + 1) * Nat.choose (3 * n) n := by ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a341920.main := by
  intro n hn
  have hr : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) * ((2 * n + 2) * (2 * n + 1)) =
      3 * (3 * n + 2) * (3 * n + 1) * (Nat.choose (3 * n) n : ℚ) := by
    exact_mod_cast ZetaAux.rel n
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have h5 : 5 * (n : ℚ) - 3 ≠ 0 := by intro h; linarith
  have hW : (Nat.choose (3 * (n + 1)) (n + 1) : ℚ) =
      3 * (3 * n + 2) * (3 * n + 1) * (Nat.choose (3 * n) n : ℚ) / ((2 * n + 2) * (2 * n + 1)) := by
    rw [eq_div_iff (by positivity)]
    exact hr
  simp only [OMA.S_oeis_a341920.a]
  push_cast
  rw [hW]
  field_simp
  ring
