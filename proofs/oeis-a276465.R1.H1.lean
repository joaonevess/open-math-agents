import OMAReductions.R_oeis_a276465_R1

namespace A9A276465
open OMA.S_oeis_a276465

def g (d : ℕ) : ℕ := if d < 10 then 100 else if d < 100 then 10 else 1

def N (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d * g d

lemma frac_eq (d : ℕ) (h0 : 0 < d) (h1 : d ≤ 100) : frac d = ((d * g d : ℕ) : ℚ) / 1000 := by
  unfold frac g
  rw [Nat.digits_len 10 d (by norm_num) (by omega)]
  by_cases ha : d < 10
  · rw [Nat.log_of_lt ha, if_pos ha]
    push_cast
    ring
  · by_cases hb : d < 100
    · rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 1) (by omega) (by omega), if_neg ha, if_pos hb]
      push_cast
      ring
    · have : d = 100 := by omega
      subst this
      rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 2) (by norm_num) (by norm_num)]
      norm_num

lemma S_eq (n : ℕ) (h1 : n ≤ 100) : S n = (N n : ℚ) / 1000 := by
  unfold S N
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdle : d ≤ n := Nat.divisor_le hd
  exact frac_eq d hdpos (by omega)

set_option maxRecDepth 100000 in
lemma N_ok1 : ∀ i, i < 25 → N (i + 1) % 1000 ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N_ok2 : ∀ i, i < 25 → N (i + 26) % 1000 ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N_ok3 : ∀ i, i < 25 → N (i + 51) % 1000 ≠ 0 := by decide +kernel

set_option maxRecDepth 100000 in
lemma N_ok4 : ∀ i, i < 25 → N (i + 76) % 1000 ≠ 0 := by decide +kernel

lemma N_ok (n : ℕ) (h1 : n ≤ 100) (h0 : 0 < n) : N n % 1000 ≠ 0 := by
  rcases Nat.lt_or_ge n 26 with h | h
  · have := N_ok1 (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at this
  rcases Nat.lt_or_ge n 51 with h' | h'
  · have := N_ok2 (n - 26) (by omega)
    rwa [show n - 26 + 26 = n by omega] at this
  rcases Nat.lt_or_ge n 76 with h'' | h''
  · have := N_ok3 (n - 51) (by omega)
    rwa [show n - 51 + 51 = n by omega] at this
  · have := N_ok4 (n - 76) (by omega)
    rwa [show n - 76 + 76 = n by omega] at this

end A9A276465

open OMA.S_oeis_a276465 A9A276465 in
theorem OMA.solution : OMA.R_oeis_a276465_R1.H1 := by
  intro n h1 h0
  constructor
  · rintro ⟨z, hz⟩
    exfalso
    rw [S_eq n h1] at hz
    have h' : ((N n : ℤ) : ℚ) = ((1000 * z : ℤ) : ℚ) := by
      push_cast
      linarith [show (N n : ℚ) = 1000 * ((N n : ℚ) / 1000) by ring]
    have h'' : (N n : ℤ) = 1000 * z := by exact_mod_cast h'
    have hd : ((1000 : ℕ) : ℤ) ∣ (N n : ℤ) := ⟨z, by rw [h'']; norm_num⟩
    have hd' : 1000 ∣ N n := Int.natCast_dvd_natCast.mp hd
    exact N_ok n h1 h0 (Nat.mod_eq_zero_of_dvd hd')
  · intro h
    omega
