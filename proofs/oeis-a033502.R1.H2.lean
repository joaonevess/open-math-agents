import OMAReductions.R_oeis_a033502_R1
import Mathlib

namespace A7A033502

theorem exp_beats (L : ℕ) (h : 20 ≤ L) : 360 + 120 * L ≤ 2 ^ L := by
  induction L, h using Nat.le_induction with
  | base => norm_num
  | succ L hL ih => rw [pow_succ]; omega

/-- Recovers `n` from the form index `j`, the base `p` and the exponent `e`. -/
def back (t : ℕ × ℕ × ℕ) : ℕ := ((t.2.1 ^ t.2.2 - 1) / (6 * (t.1 + 1)) - 13) / 14

end A7A033502

open scoped Classical in
open A7A033502 in
theorem OMA.solution : OMA.R_oeis_a033502_R1.H2 := by
  refine ⟨2 ^ 20, fun T hT => ?_⟩
  have hT0 : T ≠ 0 := by
    have : 0 < 2 ^ 20 := by norm_num
    omega
  have hL20 : 20 ≤ Nat.log 2 T := Nat.le_log_of_pow_le (by norm_num) hT
  have hTlt : T < 2 ^ (Nat.log 2 T + 1) := Nat.lt_pow_succ_log_self (by norm_num) T
  have hLT : 2 ^ Nat.log 2 T ≤ T := Nat.pow_log_le_self 2 hT0
  refine le_trans (Nat.mul_le_mul_left 2 ((Finset.card_le_card
    (t := (Finset.range 3 ×ˢ Finset.range (4 * T) ×ˢ
      Finset.range (15 + 5 * Nat.log 2 T)).image back) ?_).trans Finset.card_image_le)) ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnT, p, e, hp, he, hv⟩ := hn
    have hv' : p ^ e ≤ 18 * (14 * n + 13) + 1 := by rcases hv with h | h | h <;> omega
    have hT5 : 18 * (14 * n + 13) + 1 < 1024 * T ^ 5 := by
      have h1 : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ (by omega)
      generalize T ^ 5 = Q at h1 hnT
      omega
    have hp5 : p ^ 5 ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have hpT : p < 4 * T := by
      by_contra hc
      push Not at hc
      have h1 : (4 * T) ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left hc 5
      have h2 : (4 * T) ^ 5 = 1024 * T ^ 5 := by ring
      omega
    have he2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
    have heL : e < 15 + 5 * Nat.log 2 T := by
      have h1 : T ^ 5 < (2 ^ (Nat.log 2 T + 1)) ^ 5 := Nat.pow_lt_pow_left hTlt (by norm_num)
      have h2 : (2 ^ (Nat.log 2 T + 1)) ^ 5 * 1024 = 2 ^ (15 + 5 * Nat.log 2 T) := by
        rw [← pow_mul, show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add]
        congr 1
        ring
      have h3 : 2 ^ e < 2 ^ (15 + 5 * Nat.log 2 T) := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    rw [Finset.mem_image]
    rcases hv with h | h | h
    · refine ⟨(0, p, e), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by norm_num, hpT, heL⟩
      · show ((p ^ e - 1) / 6 - 13) / 14 = n
        rw [h]
        omega
    · refine ⟨(1, p, e), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by norm_num, hpT, heL⟩
      · show ((p ^ e - 1) / 12 - 13) / 14 = n
        rw [h]
        omega
    · refine ⟨(2, p, e), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by norm_num, hpT, heL⟩
      · show ((p ^ e - 1) / 18 - 13) / 14 = n
        rw [h]
        omega
  · simp only [Finset.card_product, Finset.card_range]
    have h1 : 360 + 120 * Nat.log 2 T ≤ T := (exp_beats _ hL20).trans hLT
    calc 2 * (3 * (4 * T * (15 + 5 * Nat.log 2 T))) = T * (360 + 120 * Nat.log 2 T) := by ring
      _ ≤ T * T := Nat.mul_le_mul_left T h1
      _ = T ^ 2 := by ring
