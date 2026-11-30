import OMAReductions.R_oeis_a059917_R1

open OMA.S_oeis_a059917

theorem OMA.solution : OMA.R_oeis_a059917_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact Nat.not_prime_of_dvd_of_lt (m := 257) (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 12289) (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 134382593) (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 59393) (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)
      (by decide +kernel)
  · exact Nat.not_prime_of_dvd_of_lt (m := 790529) (Nat.dvd_of_mod_eq_zero (by decide +kernel)) (by norm_num)
      (by decide +kernel)
