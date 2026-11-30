import OMAReductions.R_oeis_a072190_R1

theorem OMA.solution : OMA.R_oeis_a072190_R1.H2 := by
  unfold OMA.R_oeis_a072190_R1.H2
  have hp2 : ∀ p : Nat.Primes, (2 : ℝ) ≤ (p : ℝ) := fun p ↦ by exact_mod_cast p.2.two_le
  have hpos : ∀ p : Nat.Primes, 0 < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p
    have h := hp2 p
    have h1 : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have h2 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hs : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 : ℝ)) :=
      Nat.Primes.summable_rpow.mpr (by norm_num)
    refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (hr.mul_left 2)
    · have h := hp2 p
      have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      positivity
    · have h := hp2 p
      have hp0 : (0 : ℝ) < p := by linarith
      have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      rw [Real.rpow_neg hp0.le, Real.rpow_two, ← div_eq_mul_inv,
        div_le_div_iff₀ this (by positivity)]
      nlinarith
  have hlog : Summable (fun p : Nat.Primes ↦ Real.log (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
    have := Real.summable_log_one_add_of_summable hs.neg
    simpa [sub_eq_add_neg] using this
  rw [← Real.rexp_tsum_eq_tprod hpos hlog]
  exact Real.exp_pos _
