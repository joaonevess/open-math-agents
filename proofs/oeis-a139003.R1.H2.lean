import OMAReductions.R_oeis_a139003_R1
import Mathlib

namespace A7Fact

theorem bern (n T : ℕ) : n ^ T * (n + T) ≤ n * (n + 1) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ, pow_succ]
    have h1 := Nat.mul_le_mul_right (n + 1) ih
    have h2 : 0 ≤ n ^ T * T := Nat.zero_le _
    nlinarith

theorem fact_big (K S : ℕ) (hK : 1 ≤ K) (hS : 2 * K ^ 2 ≤ S) : K ^ S ≤ S.factorial := by
  obtain ⟨M, hM⟩ : ∃ M, M = K ^ 2 := ⟨_, rfl⟩
  rw [← hM] at hS
  have h := Nat.factorial_mul_pow_le_factorial (m := M) (n := S - M)
  rw [Nat.add_sub_cancel' (by omega)] at h
  calc K ^ S ≤ K ^ (2 * (S - M)) := Nat.pow_le_pow_right hK (by omega)
    _ = M ^ (S - M) := by rw [pow_mul, hM]
    _ ≤ (M + 1) ^ (S - M) := Nat.pow_le_pow_left (by omega) _
    _ ≤ M.factorial * (M + 1) ^ (S - M) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ S.factorial := h

theorem window (n : ℕ) (hn : 2 ≤ n) : ∃ threshold : ℕ, ∀ start : ℕ, threshold ≤ start →
    ∃ m j : ℕ, start ≤ m ∧ m ≤ 2 * start ∧
      n ^ (2 ^ j) ≤ m.factorial ∧ m.factorial < (n + 1) ^ (2 ^ j) := by
  classical
  refine ⟨2 * (n ^ (2 * n)) ^ 2 + n, fun S hS => ?_⟩
  have hK1 : 1 ≤ n ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  have hKS : (n ^ (2 * n)) ^ S ≤ S.factorial := fact_big _ S hK1 (by omega)
  have hnS : n ≤ S.factorial := le_trans (by omega) (Nat.self_le_factorial S)
  have hex : ∃ j, S.factorial < n ^ (2 ^ j) :=
    ⟨S.factorial, lt_of_lt_of_le (Nat.lt_pow_self (by omega))
      (Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self).le)⟩
  obtain ⟨j, hj, hjmin⟩ : ∃ j, S.factorial < n ^ (2 ^ j) ∧ ∀ i < j, n ^ (2 ^ i) ≤ S.factorial :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => by
      have := Nat.find_min hex hi
      omega⟩
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hj
    omega
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hprev := hjmin i (by omega)
  have hX2 : n ^ (2 ^ (i + 1)) = n ^ (2 ^ i) * n ^ (2 ^ i) := by
    rw [pow_succ, pow_mul, sq]
  have hSS : S.factorial * S.factorial ≤ (2 * S).factorial := by
    rw [two_mul]
    exact Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add S S)
  have hXle : n ^ (2 ^ (i + 1)) ≤ (2 * S).factorial := by
    rw [hX2]
    exact le_trans (Nat.mul_le_mul hprev hprev) hSS
  have hT : 2 * S * n ≤ 2 ^ (i + 1) := by
    by_contra h
    push Not at h
    have h1 : n ^ (2 ^ (i + 1)) ≤ n ^ (2 * n * S) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h2 : n ^ (2 * n * S) = (n ^ (2 * n)) ^ S := by rw [pow_mul]
    omega
  have hexm : ∃ m : ℕ, n ^ 2 ^ (i + 1) ≤ m.factorial := ⟨2 * S, hXle⟩
  obtain ⟨m, hm, hmmin⟩ : ∃ m : ℕ, n ^ 2 ^ (i + 1) ≤ m.factorial ∧
      ∀ k < m, k.factorial < n ^ 2 ^ (i + 1) :=
    ⟨Nat.find hexm, Nat.find_spec hexm, fun k hk => by
      have := Nat.find_min hexm hk
      omega⟩
  have hm2S : m ≤ 2 * S := by
    by_contra h
    push Not at h
    have := hmmin (2 * S) h
    omega
  have hmS : S < m := by
    by_contra h
    push Not at h
    have := Nat.factorial_le h
    omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hprevm := hmmin m' (by omega)
  refine ⟨m' + 1, i + 1, by omega, hm2S, hm, ?_⟩
  have hb := bern n (2 ^ (i + 1))
  have hX2S : 2 * S * n ^ 2 ^ (i + 1) ≤ (n + 1) ^ 2 ^ (i + 1) := by
    have h3 : 2 * S * n * n ^ 2 ^ (i + 1) ≤ (n + 2 ^ (i + 1)) * n ^ 2 ^ (i + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : n * (2 * S * n ^ 2 ^ (i + 1)) ≤ n * (n + 1) ^ 2 ^ (i + 1) := by nlinarith
    exact Nat.le_of_mul_le_mul_left h4 (by omega)
  rw [Nat.factorial_succ]
  calc (m' + 1) * m'.factorial < (m' + 1) * n ^ 2 ^ (i + 1) :=
        Nat.mul_lt_mul_of_pos_left hprevm (by omega)
    _ ≤ 2 * S * n ^ 2 ^ (i + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (n + 1) ^ 2 ^ (i + 1) := hX2S

end A7Fact

theorem OMA.solution : OMA.R_oeis_a139003_R1.H2 := fun n hn => A7Fact.window n hn
