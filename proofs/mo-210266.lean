import OMAStatements.S_mo_210266

open OMA.S_mo_210266
open PowerSeries
open scoped PowerSeries.WithPiTopology

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hz : ∀ j, n ≤ j → coeff n (g ^ (j + 1)) = 0 := by
    intro j hj
    obtain ⟨h, hh⟩ := PowerSeries.X_dvd_iff.2 hg
    rw [hh, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  have hterm : ∀ j : ℕ, coeff n (C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1)))) =
      if j ≤ n then coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1)) else 0 := by
    intro j
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with hj
    · rw [coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose,
        Nat.sub_add_cancel hj, Nat.factorial_succ]
      push_cast
      have : (j.factorial : ℚ) ≠ 0 := by positivity
      field_simp
    · simp
  have hsum : HasSum (fun j : ℕ => coeff n (C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1)))))
      (∑ j ∈ Finset.range n, coeff n (C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1))))) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have hj' : n ≤ j := by simpa using hj
    rw [hterm]
    split_ifs <;> simp [hz j hj']
  have heq : coeff n (krewerasOGF f g - C (coeff 0 f)) = ∑ j ∈ Finset.range n,
      coeff n (C (coeff (j+1) f / (j+1).factorial) *
        (X^j * ((derivative ℚ)^[j]) (g^(j+1)))) := by
    rw [krewerasOGF, add_sub_cancel_left, coeff_mk]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hterm, if_pos (by simp at hj; omega)]
  rw [heq]
  exact hsum
