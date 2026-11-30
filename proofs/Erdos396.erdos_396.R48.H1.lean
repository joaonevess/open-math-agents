import OMAReductions.R_Erdos396_erdos_396_R48
import Mathlib

namespace A8E396R48

theorem four_pow_le (n : ℕ) : 4 ^ n ≤ (n + 1) * n.centralBinom := by
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  · exact (Nat.four_pow_lt_mul_centralBinom n h).le.trans
      (Nat.mul_le_mul_right _ (Nat.le_succ n))

theorem part1 (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 = n.centralBinom ∧
    4 ^ n ≤ (n + 1) * n.centralBinom ∧
    (1 ≤ n → n.centralBinom < 4 ^ n) := by
  refine ⟨?_, four_pow_le n, fun h => Nat.centralBinom_lt_four_pow (by omega)⟩
  rw [Nat.sum_range_choose_sq, Nat.centralBinom_eq_two_mul_choose]

theorem part2 (k n : ℕ) (hkn : k < n) :
    (n - k) ^ (k + 1) ≤ n.descFactorial (k + 1) ∧
    n.descFactorial (k + 1) ≤ n ^ (k + 1) ∧
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∃ q : ℕ,
        n.centralBinom = n.descFactorial (k + 1) * q ∧
        4 ^ n ≤ (n + 1) * n ^ (k + 1) * q) := by
  have h1 : (n - k) ^ (k + 1) ≤ n.descFactorial (k + 1) := by
    have := Nat.pow_sub_le_descFactorial n (k + 1)
    have e : n + 1 - (k + 1) = n - k := by omega
    rwa [e] at this
  have h2 : n.descFactorial (k + 1) ≤ n ^ (k + 1) := Nat.descFactorial_le_pow n (k + 1)
  refine ⟨h1, h2, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, hq, ?_⟩
    calc 4 ^ n ≤ (n + 1) * n.centralBinom := four_pow_le n
      _ = (n + 1) * (n.descFactorial (k + 1) * q) := by rw [hq]
      _ ≤ (n + 1) * (n ^ (k + 1) * q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = (n + 1) * n ^ (k + 1) * q := by ring
  · rintro ⟨q, hq, -⟩
    exact ⟨q, hq⟩

end A8E396R48

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R48.H1 :=
  ⟨A8E396R48.part1, A8E396R48.part2⟩
