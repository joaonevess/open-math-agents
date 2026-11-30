import OMAReductions.R_Green40_green_40_variants_all_n_R1

theorem OMA.solution : OMA.R_Green40_green_40_variants_all_n_R1.H1 := by
  intro h
  apply ENNReal.tendsto_nhds_top
  intro M
  obtain ⟨R, hR⟩ := h (M + 1)
  filter_upwards [Filter.eventually_ge_atTop R] with r hr
  have key : ((M + 1 : ℕ) : ENNReal) ≤ Green40.f_all r := by
    unfold Green40.f_all
    refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hN⟩ := hR r hr N
    refine ⟨n, hn, ?_⟩
    unfold Green40.minDensity
    refine le_iInf₂ fun V hV => ?_
    have hb := hN V hV
    have h2 : (2 ^ n : ENNReal) ≠ 0 := by positivity
    have h3 : (2 ^ n : ENNReal) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2) (Or.inl h3)]
    exact_mod_cast hb
  calc (M : ENNReal) < ((M + 1 : ℕ) : ENNReal) := by exact_mod_cast Nat.lt_succ_self M
    _ ≤ _ := key
