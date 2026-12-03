import OMAStatements.S_mo_161917

open OMA.S_mo_161917

theorem OMA.solution : type_of% @OMA.S_mo_161917.main := by
  intro n₁ n₂ L C F h1 h2 hinj _
  have hcard : n₁ * n₂ ≤ 2 ^ L := by
    have := Fintype.card_le_of_injective F hinj
    simpa [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool] using this
  have hpos : (0 : ℝ) < ((n₁ * n₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos h1 h2
  rw [div_le_iff₀ (Real.log_pos (by norm_num))]
  calc Real.log ((n₁ * n₂ : ℕ) : ℝ) ≤ Real.log (((2 ^ L : ℕ)) : ℝ) :=
        Real.log_le_log hpos (by exact_mod_cast hcard)
    _ = L * Real.log 2 := by simp [Real.log_pow]
