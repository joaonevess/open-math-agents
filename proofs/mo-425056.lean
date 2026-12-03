import OMAStatements.S_mo_425056

namespace A5Aux

open Finset

/-- Sum of the first `K - n + 1` binomial coefficients of row `K + 1`. -/
def S (K n : ℕ) : ℕ := ∑ i ∈ range (K - n + 1), (K + 1).choose i

theorem S_aux (N m : ℕ) :
    ∑ i ∈ range (m + 1 + 1), (N + 1).choose i =
      2 * ∑ i ∈ range (m + 1), N.choose i + N.choose (m + 1) := by
  have e1 := Finset.sum_range_succ' (fun i => N.choose i) (m + 1)
  have e2 := Finset.sum_range_succ (fun i => N.choose i) (m + 1)
  have e3 := Finset.sum_range_succ' (fun i => (N + 1).choose i) (m + 1)
  have hp : ∑ i ∈ range (m + 1), (N + 1).choose (i + 1) =
      ∑ i ∈ range (m + 1), N.choose i + ∑ i ∈ range (m + 1), N.choose (i + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => Nat.choose_succ_succ N i)
  simp only [Nat.choose_zero_right] at e1 e3
  omega

theorem S_step (K n : ℕ) (hn : n ≤ K) : S (K + 1) n = 2 * S K n + (K + 1).choose n := by
  obtain ⟨m, rfl⟩ : ∃ m, K = n + m := ⟨K - n, by omega⟩
  have h1 : n + m + 1 - n = m + 1 := by omega
  have h2 : n + m - n = m := by omega
  simp only [S, h1, h2]
  rw [S_aux]
  have hN : n + m + 1 = (m + 1) + n := by omega
  have hsym : (n + m + 1).choose (m + 1) = (n + m + 1).choose n := by
    rw [hN]; exact Nat.choose_symm_add
  rw [hsym]

theorem key (w : ℕ → ℂ) (K : ℕ) :
    ∑ n ∈ range (K + 1), 1 / (2 : ℂ) ^ (n + 1) * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k * w k
      = 1 / (2 : ℂ) ^ (K + 1) * ∑ n ∈ range (K + 1), (-1) ^ n * w n * (S K n : ℂ) := by
  induction K with
  | zero => simp [S]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : ∀ n ∈ range (K + 1), (S (K + 1) n : ℂ) = 2 * (S K n : ℂ) + ((K + 1).choose n : ℂ) := by
      intro n hn
      have := S_step K n (by simpa [Nat.lt_succ_iff] using hn)
      exact_mod_cast this
    rw [Finset.sum_range_succ (fun n => (-1 : ℂ) ^ n * w n * (S (K + 1) n : ℂ)) (K + 1)]
    have hsum : ∑ n ∈ range (K + 1), (-1 : ℂ) ^ n * w n * (S (K + 1) n : ℂ) =
        2 * ∑ n ∈ range (K + 1), (-1 : ℂ) ^ n * w n * (S K n : ℂ) +
          ∑ n ∈ range (K + 1), ((K + 1).choose n : ℂ) * (-1) ^ n * w n := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hstep n hn]; ring
    have hlast : (S (K + 1) (K + 1) : ℂ) = 1 := by simp [S]
    rw [hsum, hlast]
    rw [Finset.sum_range_succ (fun k => ((K + 1).choose k : ℂ) * (-1) ^ k * w k) (K + 1)]
    simp only [Nat.choose_self, Nat.cast_one, one_mul, mul_one]
    rw [pow_succ (2 : ℂ) (K + 1)]
    field_simp
    ring

end A5Aux

open OMA.S_mo_425056

theorem OMA.solution : type_of% @OMA.S_mo_425056.main := by
  intro K s
  have hSS : ∀ n : ℕ, (A5Aux.S K n : ℂ) =
      ∑ k ∈ Finset.range (K - n + 1), ((K + 1).choose (K - n - k) : ℂ) := by
    intro n
    unfold A5Aux.S
    push_cast
    have := Finset.sum_range_reflect (fun i => ((K + 1).choose i : ℂ)) (K - n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [← this]
  unfold formula1 formula3
  rw [mul_assoc]
  congr 1
  have hk := A5Aux.key (fun k => 1 / ((k : ℂ) + 1) ^ s) K
  simp only [mul_one_div] at hk
  rw [hk]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [hSS n]

