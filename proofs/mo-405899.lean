import OMAStatements.S_mo_405899

theorem OMA.solution : type_of% @OMA.S_mo_405899.main := by
  have h : Complex.Gamma ((3:ℂ)+1) = 6 := by
    rw [show ((3:ℂ)+1) = ((3:ℕ):ℂ)+1 by norm_num, Complex.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h, Complex.Gamma_one]
  norm_num
