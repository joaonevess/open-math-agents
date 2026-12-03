import OMAStatements.S_oeis_a016729

open PowerSeries OMA.S_oeis_a016729

theorem OMA.solution : type_of% @OMA.S_oeis_a016729.main := by
  have hL : (PowerSeries.mk a * (X ^ 7 - X ^ 6 - X + 1) : PowerSeries ℤ)
      = PowerSeries.mk a * X^7 - PowerSeries.mk a * X^6 - PowerSeries.mk a * X^1 + PowerSeries.mk a := by
    rw [pow_one]; ring
  have hR : (X * (-2 * X ^ 6 + X ^ 5 + X ^ 4 + X + 1) : PowerSeries ℤ)
      = -X^7 - X^7 + X^6 + X^5 + X^2 + X^1 := by ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [OMA.S_oeis_a016729.a]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h1 : 7 ≤ m + 8 := by omega
    have h2 : 6 ≤ m + 8 := by omega
    have h3 : 1 ≤ m + 8 := by omega
    have e1 : m + 8 - 7 = m + 1 := by omega
    have e2 : m + 8 - 6 = m + 2 := by omega
    have e3 : m + 8 - 1 = m + 7 := by omega
    have n7 : m + 8 ≠ 7 := by omega
    have n6 : m + 8 ≠ 6 := by omega
    have n5 : m + 8 ≠ 5 := by omega
    have n2 : m + 8 ≠ 2 := by omega
    have n1 : m + 8 ≠ 1 := by omega
    have ea : a (m + 8) = a (m + 7) + a (m + 2) - a (m + 1) := by rw [OMA.S_oeis_a016729.a]
    simp only [h1, h2, h3, if_true, e1, e2, e3, n7, n6, n5, n2, n1, if_false, ea]
    ring
