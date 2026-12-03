import OMAStatements.S_mo_116244

theorem OMA.solution : type_of% @OMA.S_mo_116244.main := by
  intro k hk
  refine ⟨(-1) ^ (k + 1) * 2 ^ (2 * k - 1) * (bernoulli (2 * k) : ℚ) / ((2 * k).factorial : ℚ), ?_⟩
  have h := hasSum_zeta_nat (Nat.pos_iff_ne_zero.mp hk)
  convert h using 1
  push_cast
  ring
