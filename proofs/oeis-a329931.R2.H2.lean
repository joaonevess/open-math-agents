import OMAReductions.R_oeis_a329931_R2
import Mathlib

namespace A8A329931
open OMA.S_oeis_a329931

lemma P_eq (n q : ℕ) (hq : q ≤ n ^ 3 - 1) (hp : q.Prime)
    (hc : ∀ k, q < k → k ≤ n ^ 3 - 1 → ¬ k.Prime) : P n = q := by
  unfold P
  rw [Nat.findGreatest_eq_iff]
  exact ⟨hq, fun _ => hp, fun k h1 h2 => hc k h1 h2⟩

lemma case (n q : ℕ) (hq : q ≤ n ^ 3 - 1) (hp : q.Prime)
    (hc : ∀ k, q < k → k ≤ n ^ 3 - 1 → ¬ k.Prime)
    (hr : Nat.ofDigits n (Nat.digits n q).reverse < q) : a n < P n := by
  rw [a, P_eq n q hq hp hc]
  exact hr

theorem sol : ∀ n : ℕ, 4 ≤ n → n < 14 → a n < P n := by
  intro n h4 h14
  interval_cases n
  · exact case 4 61 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 5 113 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 6 211 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 7 337 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 8 509 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 9 727 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 10 997 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 11 1327 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 12 1723 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])
  · exact case 13 2179 (by norm_num) (by norm_num)
      (by intro k h1 h2; norm_num at h2; interval_cases k <;> norm_num) (by norm_num [Nat.ofDigits])

end A8A329931

theorem OMA.solution : OMA.R_oeis_a329931_R2.H2 := A8A329931.sol
