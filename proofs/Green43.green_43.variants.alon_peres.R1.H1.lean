import OMAReductions.R_Green43_green_43_variants_alon_peres_R1

theorem OMA.solution : OMA.R_Green43_green_43_variants_alon_peres_R1.H1 := by
  intro h
  filter_upwards [h] with p hp hprime A hA
  obtain ⟨n, hn⟩ := hp hprime A hA
  refine ⟨n, fun L hL => hn L ?_⟩
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ (0.49 : ℝ) := Real.rpow_nonneg hp0 _
  have h1 : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) < (L : ℝ) ^ (100 : ℕ) :=
    pow_lt_pow_left₀ hL h0 (by norm_num)
  have h2 : ((p : ℝ) ^ (0.49 : ℝ)) ^ (100 : ℕ) = (p : ℝ) ^ (49 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
    norm_num
  rw [h2] at h1
  exact_mod_cast h1
