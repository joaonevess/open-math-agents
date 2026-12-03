import OMAStatements.S_oeis_a131649

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a131649.main := by
  have ha : ∀ n : ℕ, 5 ≤ n → OMA.S_oeis_a131649.a n = 3 * (n : ℤ) ^ 2 - 17 * n + 26 := by
    intro n hn
    unfold OMA.S_oeis_a131649.a
    rw [if_neg (by omega), if_neg (by omega)]
  set b : PowerSeries ℤ := PowerSeries.mk (fun k => OMA.S_oeis_a131649.a (k + 3)) with hb
  have hL : b * (X - 1) ^ 3 = b * X ^ 3 - C (3 : ℤ) * (b * X ^ 2) + C (3 : ℤ) * (b * X ^ 1) - b := by
    have : (C (3 : ℤ) : PowerSeries ℤ) = 3 := by simp
    rw [this]; ring
  have hR : (4 * (X - 1) ^ 3 + 2 * X * ((X - 2) ^ 2 * X - 4) : PowerSeries ℤ)
      = C (2 : ℤ) * X ^ 4 - C (4 : ℤ) * X ^ 3 - C (4 : ℤ) * X ^ 2 + C (4 : ℤ) * X ^ 1 - C (4 : ℤ) := by
    have h2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := by simp
    have h4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := by simp
    rw [h2, h4]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add]
  simp only [coeff_C_mul_X_pow, coeff_C]
  simp only [coeff_C_mul, coeff_mul_X_pow']
  rcases n with _ | _ | _ | _ | _ | n
  · simp [hb, OMA.S_oeis_a131649.a]
  · simp [hb, OMA.S_oeis_a131649.a]
  · simp [hb, OMA.S_oeis_a131649.a]
  · simp [hb, OMA.S_oeis_a131649.a]
  · simp [hb, OMA.S_oeis_a131649.a]
  · simp [hb, coeff_mk]
    rw [ha (n + 2 + 3) (by omega), ha (n + 3 + 3) (by omega), ha (n + 1 + 1 + 1 + 1 + 3) (by omega),
      ha (n + 1 + 1 + 1 + 1 + 1 + 3) (by omega)]
    push_cast
    ring
