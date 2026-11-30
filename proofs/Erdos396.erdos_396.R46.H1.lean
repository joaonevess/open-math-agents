import OMAReductions.R_Erdos396_erdos_396_R46
import Mathlib

open Nat

namespace A8E396R46

theorem legendre (p m : ℕ) (hp : p.Prime) :
    (p - 1) * (m !).factorization p + (p.digits m).sum = m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := Nat.digit_sum_le p m
  omega

theorem digits_pos (p m : ℕ) (hm : m ≠ 0) : 1 ≤ (p.digits m).sum := by
  have hnil : p.digits m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero p hm)⟩

theorem desc_val (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum := by
  have e := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have h0 : (n - (k + 1))! ≠ 0 := Nat.factorial_ne_zero _
  have h1 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hv : (n !).factorization p =
      ((n - (k + 1))!).factorization p + (n.descFactorial (k + 1)).factorization p := by
    rw [← e, Nat.factorization_mul h0 h1]
    rfl
  have L1 := legendre p n hp
  have L2 := legendre p (n - (k + 1)) hp
  rw [hv, mul_add] at L1
  omega

theorem cb_val (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  have e := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
  have h0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have h1 : n ! ≠ 0 := Nat.factorial_ne_zero _
  have hv : ((2 * n)!).factorization p =
      (n.centralBinom).factorization p + (n !).factorization p + (n !).factorization p := by
    rw [← e, Nat.factorization_mul (mul_ne_zero h0 h1) h1, Nat.factorization_mul h0 h1]
    rfl
  have L1 := legendre p (2 * n) hp
  have L2 := legendre p n hp
  rw [hv, mul_add, mul_add] at L1
  omega

theorem part1 (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum ∧
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
        3 * (p.digits n).sum) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      k + 2 ≤ 3 * (p.digits n).sum) := by
  have D := desc_val p k n hp hkn
  have C := cb_val p n hp
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have iff1 : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p ↔
      (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
        3 * (p.digits n).sum := by
    rw [← Nat.mul_le_mul_left_iff hp1]
    omega
  have hs := digits_pos p (2 * n) (by omega)
  refine ⟨D, C, iff1, fun h => ?_⟩
  have := iff1.mp h
  omega

theorem part2 (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ∀ p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) →
        (k + 1) + (p.digits (n - (k + 1))).sum + (p.digits (2 * n)).sum ≤
          3 * (p.digits n).sum) := by
  have h1 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have h0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  rw [← Nat.factorization_le_iff_dvd h1 h0]
  constructor
  · intro h p hp _
    exact ((part1 p k n hp hkn).2.2.1).mp (h p)
  · intro h p
    by_cases hp : p.Prime
    · by_cases hd : p ∣ n.descFactorial (k + 1)
      · exact ((part1 p k n hp hkn).2.2.1).mpr (h p hp hd)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end A8E396R46

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R46.H1 :=
  ⟨fun p k n hp hkn => A8E396R46.part1 p k n hp hkn, A8E396R46.part2⟩
