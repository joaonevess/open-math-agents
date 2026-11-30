import OMAReductions.R_oeis_a210394_R1
import Mathlib

namespace A8A210394

open OMA.S_oeis_a210394

theorem S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k := by
  unfold S
  rw [Finset.sum_range_succ]

theorem nth_succ_le (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  obtain ⟨q, hq, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) (Nat.prime_nth_prime k).ne_zero
  have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hk : k < Nat.count Nat.Prime q := by
    by_contra h
    push Not at h
    have := (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOf_prime).mpr h
    rw [hc] at this
    omega
  have : Nat.nth Nat.Prime (k + 1) ≤ q := by
    rw [← hc]
    exact (Nat.nth_le_nth (p := Nat.Prime) Nat.infinite_setOf_prime).mpr hk
  omega

theorem key (k : ℕ) (hk : 2 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.nth_prime_two_eq_five]
    unfold S
    simp [Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  | succ k hk ih =>
    rw [S_succ]
    have := nth_succ_le k
    omega

theorem S_mono {a b : ℕ} (h : a ≤ b) : S a ≤ S b := by
  unfold S
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem S_three : S 3 = 10 := by
  unfold S
  simp [Finset.sum_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
    Nat.nth_prime_two_eq_five]

theorem mul_dvd_fact {a b T : ℕ} (ha : 0 < a) (hab : a < b) (hbT : b ≤ T) :
    a * b ∣ T.factorial := by
  have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial ha (by omega)
  have h2 : b.factorial = b * (b - 1).factorial := by
    conv_lhs => rw [show b = (b - 1) + 1 by omega]
    rw [Nat.factorial_succ, show b - 1 + 1 = b by omega]
  have h3 : a * b ∣ b.factorial := by
    rw [h2, mul_comm a b]
    exact Nat.mul_dvd_mul_left b h1
  exact h3.trans (Nat.factorial_dvd_factorial hbT)

theorem main (n m : ℕ) (hn : 4 ≤ n) (h1 : S (n - 1) < m) (h2 : m ≤ S n) (hm : ¬ m.Prime) :
    m ∣ (S (n - 1)).factorial := by
  set T := S (n - 1) with hT
  have hSn : S n = T + Nat.nth Nat.Prime (n - 1) := by
    rw [hT, ← S_succ, show n - 1 + 1 = n by omega]
  have hkey := key (n - 1) (by omega)
  have hT10 : 10 ≤ T := by
    rw [← S_three]
    exact S_mono (by omega)
  have hm2 : m ≤ 2 * T := by omega
  have hm1 : 1 < m := by omega
  set a := m.minFac with ha
  have hap : a.Prime := Nat.minFac_prime (by omega)
  have ha2 := hap.two_le
  have hsq : a ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm
  obtain ⟨b, hb⟩ : a ∣ m := Nat.minFac_dvd m
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have : a * b < a * a := Nat.mul_lt_mul_of_pos_left h (by omega)
    rw [sq] at hsq
    omega
  rcases Nat.lt_or_ge a b with hlt | hge
  · have hbT : b ≤ T := by
      have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
      omega
    rw [hb]
    exact mul_dvd_fact (by omega) hlt hbT
  · have hba : b = a := le_antisymm hge hab
    rw [hba] at hb
    have ha4 : 4 ≤ a := by
      by_contra h
      push Not at h
      have : a * a ≤ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have h2a : 2 * a ≤ T := by
      have : 4 * a ≤ a * a := Nat.mul_le_mul_right a ha4
      omega
    have := mul_dvd_fact (a := a) (b := 2 * a) (T := T) (by omega) (by omega) h2a
    rw [hb]
    exact (Nat.mul_dvd_mul_left a (Dvd.intro_left 2 rfl)).trans this

end A8A210394

theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 :=
  fun n m hn h1 h2 hm => A8A210394.main n m hn h1 h2 hm
