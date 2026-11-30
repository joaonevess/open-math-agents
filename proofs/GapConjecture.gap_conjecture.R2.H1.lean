import OMAReductions.R_GapConjecture_gap_conjecture_R2

open Filter GromovPolynomialGrowth

theorem OMA.solution : OMA.R_GapConjecture_gap_conjecture_R2.H1 := by
  intro h G _ S hS hcl hsp
  obtain ⟨C, hC, hev⟩ := h G S hS hcl hsp
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  set g : ℕ := GrowthFunction S (C * n) with hg
  set L : ℕ := Nat.log 3 g with hL
  have hL1 : 1 ≤ L := by
    by_contra hcon
    push Not at hcon
    have : L = 0 := by omega
    rw [this] at hn
    simp at hn
    omega
  have hg0 : g ≠ 0 := by
    intro h0
    have : L = 0 := by rw [hL, h0]; simp
    omega
  have hsq : Real.sqrt (n : ℝ) ≤ (L : ℝ) := by
    have h1 : ((n : ℕ) : ℝ) ≤ ((L : ℕ) : ℝ) ^ 2 := by exact_mod_cast hn
    calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((L : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = (L : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : ((3 : ℕ) ^ L : ℕ) ≤ g := Nat.pow_log_le_self 3 hg0
  have h3r : (3 : ℝ) ^ L ≤ (g : ℝ) := by exact_mod_cast h3
  have he : Real.exp (L : ℝ) ≤ (3 : ℝ) ^ L := by
    rw [← Real.exp_one_pow]
    apply pow_le_pow_left₀ (Real.exp_pos 1).le
    have := Real.exp_one_lt_d9
    linarith
  calc Real.exp (Real.sqrt (n : ℝ)) ≤ Real.exp (L : ℝ) := Real.exp_le_exp.mpr hsq
    _ ≤ (3 : ℝ) ^ L := he
    _ ≤ (g : ℝ) := h3r
