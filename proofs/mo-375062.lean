import OMAStatements.S_mo_375062

open OMA.S_mo_375062 Filter MeasureTheory
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_375062.main := by
  intro Ω _ μ _ Xn X _ _ hm1 hm2 hconv hdich
  apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop hm2 hm1
  filter_upwards [hconv, hdich] with ω hc hd
  rcases hd with ⟨c, hc0, hcX⟩ | ⟨t, ht⟩
  · have hA : ω ∈ NeverHits X := by
      intro t
      have h1 := hcX t
      have h2 : (0:ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      nlinarith
    filter_upwards [hc (c / 2) (by positivity)] with n hn
    constructor
    · intro _; exact hA
    · intro _ t
      have h1 := hcX t
      have h2 : (0:ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      have h3 := (abs_le.1 (hn t)).1
      nlinarith
  · have hA : ω ∉ NeverHits X := by
      intro h
      have := h t
      linarith
    have ht1 : (0:ℝ) < 1 + (t : ℝ) := by
      have : (0:ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      linarith
    have hε : 0 < -X ω t / (2 * (1 + (t : ℝ))) := by
      apply div_pos (by linarith) (by positivity)
    filter_upwards [hc _ hε] with n hn
    constructor
    · intro hmem
      exfalso
      have h1 : 0 < Xn n ω t := hmem t
      have h2 := (abs_le.1 (hn t)).2
      have h3 : -X ω t / (2 * (1 + (t : ℝ))) * (1 + (t : ℝ)) = -X ω t / 2 := by
        field_simp
      linarith
    · intro h
      exact absurd h hA
