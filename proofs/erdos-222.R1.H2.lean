import OMAReductions.R_erdos_222_R1

theorem OMA.solution : OMA.R_erdos_222_R1.H2 := by
  refine ⟨4, fun n hn => ?_⟩
  obtain ⟨x, hx1, hx2⟩ : ∃ x : ℕ, x ^ 2 ≤ n ∧ n < (x + 1) ^ 2 :=
    ⟨Nat.sqrt n, Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℕ, s ^ 2 ≤ n - x ^ 2 ∧ n - x ^ 2 < (s + 1) ^ 2 :=
    ⟨Nat.sqrt (n - x ^ 2), Nat.sqrt_le' _, Nat.lt_succ_sqrt' _⟩
  have hr : n - x ^ 2 ≤ 2 * x := by
    have : n < x ^ 2 + 2 * x + 1 := by nlinarith
    omega
  refine ⟨x, s + 1, by omega, ?_⟩
  have hsn : s ^ 4 ≤ 4 * n := by
    have h1 : s ^ 2 ≤ 2 * x := le_trans hs1 hr
    have h2 : s ^ 4 ≤ 4 * x ^ 2 := by nlinarith
    nlinarith
  have hle : x ^ 2 + (s + 1) ^ 2 ≤ n + (2 * s + 1) := by
    have : s ^ 2 + x ^ 2 ≤ n := by omega
    nlinarith
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ht_def
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ht1 : 1 ≤ t := Real.one_le_rpow hn1 (by norm_num)
  have ht4 : t ^ 4 = n := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsR : ((s : ℝ)) ^ 4 ≤ 4 * t ^ 4 := by
    rw [ht4]; exact_mod_cast hsn
  have hst : (s : ℝ) ≤ 3 / 2 * t := by
    by_contra hcon
    push Not at hcon
    have h0 : (0 : ℝ) ≤ 3 / 2 * t := by positivity
    have := pow_lt_pow_left₀ hcon h0 (by norm_num : (4 : ℕ) ≠ 0)
    nlinarith [pow_pos (by linarith : (0 : ℝ) < t) 4]
  have hleR : ((x ^ 2 + (s + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) + (2 * s + 1) := by
    exact_mod_cast hle
  calc ((x ^ 2 + (s + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) + (2 * s + 1) := hleR
    _ ≤ n + 4 * t := by linarith
