import OMAStatements.S_mo_395759

theorem OMA.solution : type_of% @OMA.S_mo_395759.main := by
  intro a b hab f hf
  have hd : ContDiff ℝ 1 (deriv f) := by
    have h2 : ContDiff ℝ (1 + 1) f := by
      have : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
      rw [this]; exact hf
    exact (contDiff_succ_iff_deriv.mp h2).2.2
  have hg : ContDiff ℝ 1 (fun y => Real.arctan (deriv f y)) :=
    Real.contDiff_arctan.comp hd
  have hgd : Differentiable ℝ (fun y => Real.arctan (deriv f y)) :=
    hg.differentiable (by norm_num)
  have hgc : Continuous (deriv (fun y => Real.arctan (deriv f y))) :=
    hg.continuous_deriv le_rfl
  have hs : Continuous (fun x => Real.sqrt (1 + (deriv f x)^2)) := by
    have := hd.continuous
    fun_prop
  have hL : 0 < ∫ x in a..b, Real.sqrt (1 + (deriv f x)^2) := by
    have h1 : ∫ x in a..b, (1 : ℝ) ≤ ∫ x in a..b, Real.sqrt (1 + (deriv f x)^2) := by
      apply intervalIntegral.integral_mono_on hab.le
      · exact intervalIntegrable_const
      · exact hs.intervalIntegrable _ _
      · intro x _
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (deriv f x)])
    have h2 : ∫ x in a..b, (1 : ℝ) = b - a := by simp
    linarith
  have hF : ∫ x in a..b, deriv (fun y => Real.arctan (deriv f y)) x =
      Real.arctan (deriv f b) - Real.arctan (deriv f a) :=
    intervalIntegral.integral_deriv_eq_sub' (fun y => Real.arctan (deriv f y)) rfl
      (fun x _ => hgd x) hgc.continuousOn
  rw [intervalIntegral.integral_sub (hgc.intervalIntegrable _ _)
    ((hs.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul, hF]
  field_simp
  ring
