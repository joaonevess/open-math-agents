import OMAReductions.R_mo_103359_R1

open Filter Topology Real

theorem OMA.solution : OMA.R_mo_103359_R1.H2 := by
  intro p q α hq hp hpq hg
  have hlq : Tendsto (fun i => log (q i) / q i) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hq
    simp only [pow_one, one_mul, add_zero] at h
    exact h
  have hlp : Tendsto (fun i => (log (p i))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_log_atTop.comp hp).inv_tendsto_atTop
  have hB : Tendsto (fun i => (1 + (p i - q i) / log (q i) * (log (q i) / q i)) *
      ((p i - q i) / log (q i) * (log (p i))⁻¹)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hg.mul hlq) |>.mul (hg.mul hlp)
    simpa using h
  have hbound : ∀ i, ‖p i / log (p i) - q i / log (q i) - (p i - q i) / log (q i)‖ ≤
      (1 + (p i - q i) / log (q i) * (log (q i) / q i)) *
      ((p i - q i) / log (q i) * (log (p i))⁻¹) := by
    intro i
    obtain ⟨h1, h2⟩ := hpq i
    have hq0 : 0 < q i := by linarith
    have hp0 : 0 < p i := by linarith
    have ha : 0 < log (q i) := Real.log_pos h1
    have hb : log (q i) ≤ log (p i) := Real.log_le_log hq0 h2
    have hb0 : 0 < log (p i) := lt_of_lt_of_le ha hb
    have hD : log (p i) - log (q i) ≤ (p i - q i) / q i := by
      have h := Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
      rw [Real.log_div hp0.ne' hq0.ne'] at h
      rw [sub_div, div_self hq0.ne']
      linarith
    have hid : p i / log (p i) - q i / log (q i) - (p i - q i) / log (q i) =
        -(p i * (log (p i) - log (q i)) / (log (q i) * log (p i))) := by
      field_simp
      ring
    have hR : (1 + (p i - q i) / log (q i) * (log (q i) / q i)) *
        ((p i - q i) / log (q i) * (log (p i))⁻¹) =
        p i * ((p i - q i) / q i) / (log (q i) * log (p i)) := by
      field_simp
      ring
    have hab : 0 < log (q i) * log (p i) := mul_pos ha hb0
    rw [Real.norm_eq_abs, hid, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg hp0.le (by linarith)) hab.le), hR]
    apply div_le_div_of_nonneg_right _ hab.le
    exact mul_le_mul_of_nonneg_left hD hp0.le
  have h0 := squeeze_zero_norm hbound hB
  have h := h0.add hg
  simpa using h
