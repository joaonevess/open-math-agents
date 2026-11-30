import OMAReductions.R_Erdos52_erdos_52_R2_H2_R1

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

theorem OMA.solution : OMA.R_Erdos52_erdos_52_R2_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨hmpos, hm1⟩ := ceil_inv (ε / 2) (by positivity)
  set k := max 3 ⌈1 / (ε / 2)⌉₊ with hk
  have hk3 : 3 ≤ k := le_max_left _ _
  have hk0 : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 1 / (k : ℝ) ≤ ε / 2 := by
    refine le_trans ?_ hm1
    apply one_div_le_one_div_of_le (by exact_mod_cast hmpos)
    exact_mod_cast le_max_right _ _
  obtain ⟨K, M, hM, hKM⟩ := h k hk3
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨K, 1 / M, by positivity, fun A hA hmax => ?_⟩
  have ha1 : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  have ha0 : (0 : ℝ) ≤ A.card := by positivity
  set X := max (A + A).card (A * A).card with hX
  have hXR : (X : ℝ) = max ((A + A).card : ℝ) ((A * A).card : ℝ) := by
    rw [hX, Nat.cast_max]
  rw [← hXR] at hmax
  have hint : (M * X) ^ k < A.card ^ (2 * k - 2) := by
    have h1 : ((M : ℝ) * X) < (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) := by
      have hm' : (X : ℝ) < (A.card : ℝ) ^ (2 - ε) / M := by
        rwa [div_mul_eq_mul_div, one_mul] at hmax
      rw [lt_div_iff₀ hMR] at hm'
      have hle : (A.card : ℝ) ^ (2 - ε) ≤ (A.card : ℝ) ^ (2 - 2 / (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le ha1 (by
          have : 2 / (k : ℝ) = 2 * (1 / k) := by ring
          linarith)
      linarith [mul_comm (M : ℝ) X]
    have h2 := pow_lt_pow_left₀ h1 (by positivity) hk0
    rw [rpow_pow_eq _ ha0 k (2 * k - 2) _ hk0 (by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp)] at h2
    exact_mod_cast h2
  obtain ⟨I, a, d, hd, hI, hpow⟩ := hKM A hA hint
  refine ⟨I, a, d, hd, hI, ?_⟩
  have hroot : (A.card : ℝ) ^ (2 - 1 / (k : ℝ)) ≤ (I.card : ℝ) ^ 2 := by
    apply le_of_pow_le_pow_left₀ hk0 (by positivity)
    rw [rpow_pow_eq _ ha0 k (2 * k - 1) _ hk0]
    · exact_mod_cast hpow
    · rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  exact le_trans (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)) hroot
