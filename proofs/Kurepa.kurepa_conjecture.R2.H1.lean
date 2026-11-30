import OMAReductions.R_Kurepa_kurepa_conjecture_R2
import Mathlib

open Finset

namespace A8Kurepa

theorem d_eq (n : ℕ) :
    (numDerangements n : ℝ) = (n.factorial : ℝ) * ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) := by
  induction n with
  | zero => simp [numDerangements_zero]
  | succ n ih =>
    have h := numDerangements_succ n
    have h' : (numDerangements (n + 1) : ℝ) = ((n : ℝ) + 1) * numDerangements n - (-1) ^ n := by
      exact_mod_cast h
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [h', ih, Finset.sum_range_succ _ (n + 1), Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem bound (m : ℕ) (hm : 0 < m) (he : Even m) :
    1 / ((m : ℝ) + 2) < (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) ∧
    (numDerangements m : ℝ) - (m.factorial : ℝ) * Real.exp (-1) < 1 / ((m : ℝ) + 1) := by
  have p0 : (-1 : ℝ) ^ m = 1 := he.neg_one_pow
  have p1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, p0]; ring
  have p2 : (-1 : ℝ) ^ (m + 2) = 1 := by rw [pow_add, p0]; ring
  have p3 : (-1 : ℝ) ^ (m + 3) = -1 := by rw [pow_add, p0]; ring
  have hsum : ∑ k ∈ range (m + 4), (-1 : ℝ) ^ k / (k.factorial : ℝ) =
      ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) - 1 / ((m + 1).factorial : ℝ) +
        1 / ((m + 2).factorial : ℝ) - 1 / ((m + 3).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, p1, p2, p3]
    ring
  have f1 : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have f2 : ((m + 2).factorial : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have f3 : ((m + 3).factorial : ℝ) =
      ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have f4 : ((m + 4).factorial : ℝ) =
      ((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    push_cast [Nat.factorial_succ]; ring
  have hb := Real.exp_bound (x := -1) (by norm_num) (n := m + 4) (by omega)
  simp only [abs_neg, abs_one, one_pow, one_mul] at hb
  push_cast at hb
  have hq : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hy : (0 : ℝ) ≤ (m : ℝ) := by positivity
  set q := (m.factorial : ℝ) with hq_def
  set S := ∑ k ∈ range (m + 4), (-1 : ℝ) ^ k / (k.factorial : ℝ) with hS
  set E := Real.exp (-1) with hE
  set y := (m : ℝ) with hy_def
  have hval : (numDerangements m : ℝ) - q * E =
      1 / (y + 1) - 1 / ((y + 2) * (y + 1)) + 1 / ((y + 3) * (y + 2) * (y + 1)) - q * (E - S) := by
    have hsum2 : ∑ k ∈ range (m + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) =
        S + 1 / ((m + 1).factorial : ℝ) - 1 / ((m + 2).factorial : ℝ) +
          1 / ((m + 3).factorial : ℝ) := by
      rw [hsum]; ring
    rw [d_eq m, hsum2, f1, f2, f3]
    field_simp
    ring
  have hu : |q * (E - S)| ≤ (y + 5) / ((y + 4) ^ 2 * (y + 3) * (y + 2) * (y + 1)) := by
    rw [abs_mul, abs_of_pos hq]
    calc q * |E - S| ≤ q * ((y + 4 + 1) / (((m + 4).factorial : ℝ) * (y + 4))) := by
          gcongr
      _ = (y + 5) / ((y + 4) ^ 2 * (y + 3) * (y + 2) * (y + 1)) := by
          rw [f4]
          field_simp
          ring
  rw [abs_le] at hu
  have hk1 : (y + 5) / ((y + 4) ^ 2 * (y + 3) * (y + 2) * (y + 1)) <
      1 / ((y + 3) * (y + 2) * (y + 1)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hP : (0:ℝ) < (y + 3) * (y + 2) * (y + 1) := by positivity
    have hd : (0:ℝ) < (y + 4) ^ 2 - (y + 5) := by nlinarith
    nlinarith [mul_pos hP hd]
  have hk2 : 1 / ((y + 3) * (y + 2) * (y + 1)) +
      (y + 5) / ((y + 4) ^ 2 * (y + 3) * (y + 2) * (y + 1)) < 1 / ((y + 2) * (y + 1)) := by
    have h2 : 2 / ((y + 3) * (y + 2) * (y + 1)) ≤ 1 / ((y + 2) * (y + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hP : (0:ℝ) < (y + 2) * (y + 1) := by positivity
      nlinarith [mul_pos hP hP]
    have h3 : 2 / ((y + 3) * (y + 2) * (y + 1)) =
        1 / ((y + 3) * (y + 2) * (y + 1)) + 1 / ((y + 3) * (y + 2) * (y + 1)) := by ring
    linarith
  have e1 : 1 / (y + 2) = 1 / (y + 1) - 1 / ((y + 2) * (y + 1)) := by
    field_simp
    ring
  rw [hval]
  constructor
  · linarith
  · linarith

end A8Kurepa

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R2.H1 :=
  fun m hm he => A8Kurepa.bound m hm he
