import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1

theorem OMA.solution : OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1.H1 := by
  intro h k m χ hk hm
  obtain ⟨t, ht, H⟩ := h k m χ hk hm
  refine ⟨(t : ℝ)⁻¹, by positivity, fun n col => ?_⟩
  rcases H n col with H1 | ⟨S, hS, hc⟩
  · exact Or.inl H1
  · refine Or.inr ⟨S, ?_, hc⟩
    have h1 : (n : ℝ) ≤ (S.card : ℝ) ^ t := by exact_mod_cast hS
    calc (n : ℝ) ^ (t : ℝ)⁻¹ ≤ ((S.card : ℝ) ^ t) ^ (t : ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (S.card : ℝ) := Real.pow_rpow_inv_natCast (by positivity) (by omega)
