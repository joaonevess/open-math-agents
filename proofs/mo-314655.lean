import OMAStatements.S_mo_314655

theorem OMA.solution : type_of% @OMA.S_mo_314655.main := by
  intro α s Φ Ψ U _ hU n x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, hU (x - (n : ℝ) * α), Finset.sum_range_succ, Finset.prod_range_succ]
    have : x - (n : ℝ) * α - α = x - ((n + 1 : ℕ) : ℝ) * α := by push_cast; ring
    rw [this]
    ring
