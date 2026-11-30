import OMAReductions.R_oeis_a248008_R1

theorem OMA.solution : OMA.R_oeis_a248008_R1.H2 := by
  intro n p hn hp hpn hd
  refine ⟨p, hp.pos, ?_⟩
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  have hs : ArithmeticFunction.sigma 1 p = p + 1 := by
    have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    rw [pow_one] at h
    rw [h, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, hs]
  have key : (p + 1) * ArithmeticFunction.sigma 1 n + (n - 1) * ArithmeticFunction.sigma 1 n
      = (p + n) * ArithmeticFunction.sigma 1 n := by
    rw [← add_mul]
    congr 1
    omega
  have h2 : p + n ∣ (p + 1) * ArithmeticFunction.sigma 1 n + (n - 1) * ArithmeticFunction.sigma 1 n := by
    rw [key]
    exact dvd_mul_right _ _
  exact (Nat.dvd_add_left hd).mp h2
