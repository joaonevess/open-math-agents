import OMAReductions.R_Erdos52_erdos_52_R1_H2_R1

open Finset
open scoped Pointwise

namespace A5Ceil
lemma ceil_inv (ε : ℝ) (hε : 0 < ε) : 0 < ⌈1 / ε⌉₊ ∧ 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
  have hkpos : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < ⌈1 / ε⌉₊ := by exact_mod_cast hkpos
  refine ⟨hkpos, ?_⟩
  rw [div_le_iff₀ hkR]
  have := (div_le_iff₀ hε).mp (Nat.le_ceil (1 / ε))
  linarith [mul_comm ε (⌈1 / ε⌉₊ : ℝ)]

/-- `x ^ (a / m)` raised to `m`. -/
lemma rpow_pow_eq (x : ℝ) (hx : 0 ≤ x) (m e : ℕ) (r : ℝ) (hm : m ≠ 0) (he : r * m = e) :
    (x ^ r) ^ m = x ^ e := by
  rw [← Real.rpow_natCast (x ^ r), ← Real.rpow_mul hx, he, Real.rpow_natCast]
end A5Ceil

open A5Ceil

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R1_H2_R1.H1 := by
  intro E P h ε hε hε1
  obtain ⟨hmpos, hm1⟩ := ceil_inv ε hε
  set m := ⌈1 / ε⌉₊
  have hm0 : m ≠ 0 := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  obtain ⟨A, hA, hAM⟩ := h m hmpos
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  refine ⟨1 / A, by positivity, fun S M hP hE => ?_⟩
  rcases Nat.eq_zero_or_pos S.card with h0 | hs
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by linarith), mul_zero]; positivity
  have hs1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ S.card := by positivity
  -- integer hypothesis
  have hint : S.card ^ (2 * m + 1) < (E S) ^ m := by
    have h1 : (S.card : ℝ) ^ (2 + 1 / (m : ℝ)) < E S :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)) hE
    have h2 := pow_lt_pow_left₀ h1 (by positivity) hm0
    rw [rpow_pow_eq _ hs0 m (2 * m + 1) _ hm0 (by push_cast; field_simp)] at h2
    exact_mod_cast h2
  have hc := hAM S M hP hint
  have hroot : (S.card : ℝ) ^ (2 - 1 / (m : ℝ)) ≤ A * M := by
    apply le_of_pow_le_pow_left₀ hm0 (by positivity)
    rw [rpow_pow_eq _ hs0 m (2 * m - 1) _ hm0]
    · exact_mod_cast hc
    · rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have hmono : (S.card : ℝ) ^ (2 - ε) ≤ (S.card : ℝ) ^ (2 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hAR]
  linarith [mul_comm (A : ℝ) M]
