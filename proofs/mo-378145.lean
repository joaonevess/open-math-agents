import OMAStatements.S_mo_378145

theorem OMA.solution : type_of% @OMA.S_mo_378145.main := by
  intro h
  obtain ⟨_, hconv⟩ := h
  have h3 : (5 : ℝ) * Real.log 2 < 4 * Real.log 3 := by
    have : Real.log ((2 : ℝ) ^ 5) < Real.log ((3 : ℝ) ^ 4) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using this
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by simp [Real.log_pow]
    rw [← this]; norm_num
  have hx : ((3 : ℝ), (1 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_prod, Set.mem_Ioi]; norm_num
  have hy : ((1 : ℝ), (3 : ℝ)) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_prod, Set.mem_Ioi]; norm_num
  have key := hconv hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk] at key
  have e1 : (1 / 2 : ℝ) * 3 + 1 / 2 * 1 = 2 := by norm_num
  have e2 : (1 / 2 : ℝ) * 1 + 1 / 2 * 3 = 2 := by norm_num
  rw [e1, e2] at key
  have e3 : (1 : ℝ) + 2 = 3 := by norm_num
  have e4 : (1 : ℝ) + 1 = 2 := by norm_num
  have e5 : (1 : ℝ) + 3 = 4 := by norm_num
  simp only [e3, e4, e5, h4] at key
  linarith
