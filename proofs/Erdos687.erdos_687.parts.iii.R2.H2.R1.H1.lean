import OMAReductions.R_Erdos687_erdos_687_parts_iii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R2_H2_R1.H1 := by
  intro ε hε
  set k := ⌈1 / ε⌉₊ with hk
  have hkpos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hk1 : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := Nat.le_ceil (1 / ε)
    rw [← hk] at this
    have := (div_le_iff₀ hε).mp this
    linarith [mul_comm ε (k : ℝ)]
  refine ⟨k, hkpos, fun x B hxB => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have h1 : (x : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ B :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans hxB
  have h2 : ((x : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ (B : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  rw [← Real.rpow_natCast ((x : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at h2
  have : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    push_cast; field_simp
  rw [this, Real.rpow_natCast] at h2
  exact_mod_cast h2
