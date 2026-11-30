import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1

namespace A5Root

/-- From `s ^ k ≤ A ^ k * n ^ (c * k - 1)` get `s ≤ A * n ^ (c - 1 / k)`. -/
lemma root (s A n k c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (h : s ^ k ≤ A ^ k * n ^ (c * k - 1)) :
    (s : ℝ) ≤ A * (n : ℝ) ^ ((c : ℝ) - 1 / k) := by
  have hk0 : k ≠ 0 := by omega
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 0 ≤ (A : ℝ) * (n : ℝ) ^ ((c : ℝ) - 1 / k) := by positivity
  apply le_of_pow_le_pow_left₀ hk0 hy
  rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0]
  have hexp : ((c : ℝ) - 1 / k) * (k : ℝ) = ((c * k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ c * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hk0)
    rw [Nat.cast_sub this]
    push_cast
    field_simp
  rw [hexp, Real.rpow_natCast]
  exact_mod_cast h

end A5Root

theorem OMA.solution : OMA.R_Erdos159_erdos_159_R1_H1_R1.H1 := by
  rintro ⟨k, A, hk, hA, h⟩
  refine ⟨1 / k, A, by positivity, ?_, by exact_mod_cast hA, ?_⟩
  · rw [div_le_one (by positivity)]; exact_mod_cast hk
  · intro n m G S hn h1 h2 h3 h4
    have := A5Root.root S.card A n k 2 hk (by norm_num) (h n m G S hn h1 h2 h3 h4)
    simpa using this
