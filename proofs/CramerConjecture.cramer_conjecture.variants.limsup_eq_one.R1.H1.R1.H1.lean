import OMAReductions.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1

theorem OMA.solution :
    OMA.R_CramerConjecture_cramer_conjecture_variants_limsup_eq_one_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : (0 : ℕ) < k := by exact_mod_cast hkpos
    omega
  have hkε : 1 < (k : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hk; linarith
  obtain ⟨N, hN⟩ := h k hk1
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have key := hN n hn
  have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime n
  have hp2 : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hp.one_lt
  have hL : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) := Real.log_pos hp2
  have hL2 : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) ^ 2 := by positivity
  unfold CramerConjecture.cramerRatio
  rw [div_le_iff₀ hL2]
  nlinarith [mul_pos (sub_pos.mpr hkε) hL2]
