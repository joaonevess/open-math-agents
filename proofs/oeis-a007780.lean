import OMAStatements.S_oeis_a007780

namespace ZetaAux
open PowerSeries

lemma coeff_mul_aux (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * (1 - 3 * X ^ 2)) = coeff n f - 3 * (if 2 ≤ n then coeff (n - 2) f else 0) := by
  have : f * (1 - 3 * X ^ 2) = f - C 3 * (f * X ^ 2) := by
    rw [mul_sub, mul_one]
    congr 1
    rw [show (3 : PowerSeries ℤ) = C 3 by simp]
    ring
  rw [this, map_sub, coeff_C_mul, coeff_mul_X_pow']

lemma rhs_eq : (X * (1 + 2 * X - 7 * X ^ 5 - 9 * X ^ 6 - 13 * X ^ 7 - 27 * X ^ 8 - 30 * X ^ 9
      - 27 * X ^ 10 - 9 * X ^ 11 - 75 * X ^ 13 - 243 * X ^ 14 - 18 * X ^ 15 : PowerSeries ℤ)) =
      X + C 2 * X ^ 2 - C 7 * X ^ 6 - C 9 * X ^ 7 - C 13 * X ^ 8 - C 27 * X ^ 9 - C 30 * X ^ 10
      - C 27 * X ^ 11 - C 9 * X ^ 12 - C 75 * X ^ 14 - C 243 * X ^ 15 - C 18 * X ^ 16 := by
  simp only [map_ofNat]
  ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a007780.main := by
  ext n
  rw [ZetaAux.coeff_mul_aux, ZetaAux.rhs_eq]
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X, PowerSeries.coeff_mk]
  rcases Nat.lt_or_ge n 17 with h | h
  · interval_cases n <;> decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    have h2 : 2 ≤ m + 17 := by omega
    have e : m + 17 - 2 = m + 15 := by omega
    have e2 : OMA.S_oeis_a007780.a (m + 17) = 3 * OMA.S_oeis_a007780.a (m + 15) := rfl
    rw [if_pos h2, e, e2]
    simp
