import OMAStatements.S_mo_250738

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_250738.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have hm : Measurable (fun z : ℝ => min 1 ((u * z) ^ 2)) := by fun_prop
    have hi1 : Integrable (fun z : ℝ => min 1 ((u * z) ^ 2)) (Measure.dirac (1 : ℝ)) :=
      integrable_dirac enorm_lt_top
    have hi2 : Integrable (fun z : ℝ => min 1 ((u * z) ^ 2)) (Measure.dirac (-1 : ℝ)) :=
      integrable_dirac enorm_lt_top
    rw [integral_add_measure hi1 hi2, integral_dirac, integral_dirac]
    simp only [mul_one, mul_neg, neg_sq]
    ring
  · intro u
    have : min 1 (u ^ 2) ≤ 1 := min_le_left _ _
    linarith
  · intro Ω _ μ f hf
    have hs : MeasurableSet {x | |f x| ≤ 1} := measurableSet_le hf.abs measurable_const
    rw [← lintegral_add_compl _ hs]
    congr 1
    · apply setLIntegral_congr_fun hs
      intro x hx
      have hx' : |f x| ≤ 1 := hx
      have : f x ^ 2 ≤ 1 := by
        have := sq_le_one_iff_abs_le_one (f x) |>.mpr hx'
        exact this
      dsimp only
      rw [min_eq_right this]
    · have hc : {x | |f x| ≤ 1}ᶜ = {x | 1 < |f x|} := by
        ext x; simp
      rw [hc]
      have hs' : MeasurableSet {x | 1 < |f x|} := measurableSet_lt measurable_const hf.abs
      rw [setLIntegral_congr_fun hs' (g := fun _ => 1)]
      · simp
      · intro x hx
        have hx' : 1 < |f x| := hx
        have : 1 ≤ f x ^ 2 := by
          have := sq_lt_sq' (by linarith [abs_nonneg (f x)] : -|f x| < 1) hx'
          nlinarith [sq_abs (f x)]
        simp [min_eq_left this]
