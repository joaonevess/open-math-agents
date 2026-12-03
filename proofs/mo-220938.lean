import OMAStatements.S_mo_220938

theorem OMA.solution : type_of% @OMA.S_mo_220938.main := by
  intro n
  have h := Nat.succ_dvd_centralBinom n
  have h2 : catalan n = Nat.centralBinom n / (n + 1) := catalan_eq_centralBinom_div n
  have h3 : (n + 1) * catalan n = Nat.centralBinom n := by
    rw [h2]; exact Nat.mul_div_cancel' h
  have : ((n + 1) * catalan n : ℕ) = Nat.choose (2 * n) n := by
    rw [h3]; rfl
  exact_mod_cast this
