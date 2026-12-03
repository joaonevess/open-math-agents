import OMAStatements.S_mo_135036

theorem OMA.solution : type_of% @OMA.S_mo_135036.main := by
  intro u f c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x t ht0 ht3
    have hu : 0 < 10 + (1 - t) * Real.arctan x := by
      have h1 := Real.arctan_lt_pi_div_two x
      have h2 := Real.neg_pi_div_two_lt_arctan x
      have hpi := Real.pi_lt_four
      have h3 : 0 < 3 - t := by linarith
      nlinarith [mul_pos h3 (show 0 < Real.arctan x + Real.pi / 2 by linarith)]
    have e1 : deriv (fun y => u (y, t)) = fun y => (1 - t) * (1 + y ^ 2)⁻¹ := by
      funext y
      exact (((Real.hasDerivAt_arctan' y).const_mul (1 - t)).const_add 10).deriv
    have e2 : deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x
        = (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) := by
      have hne : (1 + x ^ 2) ≠ 0 := by positivity
      have h := ((((hasDerivAt_pow 2 x).const_add 1).inv hne).const_mul (1 - t))
      have h2 : deriv (fun y : ℝ => (1 - t) * (1 + y ^ 2)⁻¹) x
          = (1 - t) * (-(↑2 * x ^ (2 - 1)) / (1 + x ^ 2) ^ 2) := h.deriv
      rw [h2]
      norm_num
    have e3 : deriv (fun s => u (x, s)) t = -Real.arctan x := by
      have h := (((hasDerivAt_id t).const_sub 1).mul_const (Real.arctan x)).const_add 10
      have h' : deriv (fun s => u (x, s)) t = -1 * Real.arctan x := h.deriv
      rw [h']; ring
    rw [e1, e2, e3]
    show (1 - t) * (-(2 * x) / (1 + x ^ 2) ^ 2) +
      (-2 * Real.arctan x + 2 * x * (1 - t) / (1 + x ^ 2) ^ 2) /
        (10 + (1 - t) * Real.arctan x) * (10 + (1 - t) * Real.arctan x)
      - -Real.arctan x = -Real.arctan x
    rw [div_mul_cancel₀ _ hu.ne']
    have hne : (1 + x ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  · intro a b hab
    show 10 + (1 - 0) * Real.arctan a ≤ 10 + (1 - 0) * Real.arctan b
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro t _ _ a b hab
    show -Real.arctan b ≤ -Real.arctan a
    have := Real.arctan_strictMono.monotone hab
    linarith
  · intro h
    have h1 := h (show (0:ℝ) ≤ 1 by norm_num)
    change 10 + (1 - 2) * Real.arctan 0 ≤ 10 + (1 - 2) * Real.arctan 1 at h1
    rw [Real.arctan_zero, Real.arctan_one] at h1
    have := Real.pi_pos
    linarith
