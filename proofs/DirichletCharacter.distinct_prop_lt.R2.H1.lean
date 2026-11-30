import OMAReductions.R_DirichletCharacter_distinct_prop_lt_R2

namespace A5Bridge

theorem key (c : ℝ) (A B : ℝ → ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → ∃ T₀ : ℝ, ∀ T ≥ T₀, (j:ℝ) * (c * (A T : ℝ) - (B T : ℝ)) ≤ (A T : ℝ)) :
    ∃ o : ℝ → ℝ, o =o[Filter.atTop] (1 : ℝ → ℝ) ∧ ∀ T, (c - o T) * (A T : ℝ) ≤ (B T : ℝ) := by
  refine ⟨fun T => max 0 ((c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)), ?_, ?_⟩
  · rw [show (1 : ℝ → ℝ) = fun _ => (1:ℝ) from rfl, Asymptotics.isLittleO_one_iff]
    rw [tendsto_order]
    constructor
    · intro a ha
      exact Filter.Eventually.of_forall fun T => lt_of_lt_of_le ha (le_max_left _ _)
    · intro b hb
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb
      obtain ⟨T₀, hT₀⟩ := h (n+1) (by omega)
      rw [Filter.eventually_atTop]
      refine ⟨T₀, fun T hT => lt_of_le_of_lt ?_ hn⟩
      have hj := hT₀ T hT
      push_cast at hj
      apply max_le (by positivity)
      rcases (Nat.cast_nonneg (A T) : (0:ℝ) ≤ A T).eq_or_lt with h0 | h0
      · rw [← h0, div_zero]; positivity
      · rw [div_le_div_iff₀ h0 (by positivity)]
        linarith
  · intro T
    rcases (Nat.cast_nonneg (A T) : (0:ℝ) ≤ A T).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have e : (c - (c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)) * (A T : ℝ) = (B T : ℝ) := by
        field_simp; ring
      calc (c - max 0 ((c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ))) * (A T : ℝ)
          ≤ (c - (c * (A T : ℝ) - (B T : ℝ)) / (A T : ℝ)) * (A T : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ h0.le
            exact sub_le_sub_left (le_max_right _ _) c
        _ = (B T : ℝ) := e

end A5Bridge

open ZetaZeros in
theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_lt_R2.H1 := by
  intro M hM χ hex
  obtain ⟨a, b, hb, hab, h⟩ := hex
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨o, ho, hle⟩ := A5Bridge.key ((a:ℝ) / b) (fun T => N (DirichletCharacter.LFunction χ) T (2 * T))
    (fun T => Nd (DirichletCharacter.LFunction χ) T (2 * T)) (by
      intro j hj
      obtain ⟨T₀, hT₀⟩ := h j hj
      refine ⟨T₀, fun T hT => ?_⟩
      have h3 := hT₀ T hT
      set X := N (DirichletCharacter.LFunction χ) T (2 * T)
      set Y := Nd (DirichletCharacter.LFunction χ) T (2 * T)
      have h4 : ((j * a * X : ℕ) : ℝ) ≤ ((j * b * Y + b * X : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h4
      have e : (j:ℝ) * ((a:ℝ) / b * (X:ℝ) - (Y:ℝ)) = ((j:ℝ) * a * X - j * b * Y) / b := by
        field_simp
      rw [e, div_le_iff₀ hbR]
      linarith)
  exact ⟨(a:ℝ) / b, hab, o, ho, fun T _ => hle T⟩
