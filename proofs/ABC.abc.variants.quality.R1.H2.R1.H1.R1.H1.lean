import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1

namespace A8ABC

lemma radical_pos (n : ℕ) : 0 < ABC.radical n := by
  unfold ABC.radical
  apply Finset.prod_pos
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).pos

lemma one_le_radical (n : ℕ) : (1 : ℝ) ≤ (ABC.radical n : ℝ) := by
  exact_mod_cast radical_pos n

lemma pow_bound {R c ε : ℝ} {m : ℕ} (hR : 1 ≤ R) (hm : 1 ≤ m) (hmε : 1 ≤ (m : ℝ) * ε)
    (h : R ^ (1 + ε) < c) : R ^ (m + 1) < c ^ m := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hle : R ^ ((m : ℝ) + 1) ≤ R ^ ((1 + ε) * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by nlinarith)
  rw [Real.rpow_mul hR0, Real.rpow_natCast] at hle
  rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at hle
  have hlt : (R ^ (1 + ε)) ^ m < c ^ m :=
    pow_lt_pow_left₀ h (Real.rpow_nonneg hR0 _) (by omega)
  linarith

lemma pow_bound2 {R S c ε : ℝ} {m : ℕ} (hR : 1 ≤ R) (hS : 0 ≤ S) (hm : 1 ≤ m)
    (hmε : 1 ≤ (m : ℝ) * ε) (h : S ^ 2 * R ^ ε < c) : S ^ (2 * m) * R < c ^ m := by
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hle : R ^ (1 : ℝ) ≤ R ^ (ε * (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  rw [Real.rpow_one, Real.rpow_mul hR0, Real.rpow_natCast] at hle
  have hlt : (S ^ 2 * R ^ ε) ^ m < c ^ m :=
    pow_lt_pow_left₀ h (by positivity) (by omega)
  rw [mul_pow, ← pow_mul] at hlt
  have hS2 : 0 ≤ S ^ (2 * m) := by positivity
  calc S ^ (2 * m) * R ≤ S ^ (2 * m) * (R ^ ε) ^ m := mul_le_mul_of_nonneg_left hle hS2
    _ < c ^ m := hlt

end A8ABC

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hmε : 1 ≤ (m : ℝ) * ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hmdef]; push_cast; ring
    have h3 : 1 / ε * ε = 1 := by field_simp
    nlinarith
  obtain ⟨K, hK⟩ := h m hm
  refine ⟨K, hK.subset ?_⟩
  rintro ⟨a, b, c⟩ hx
  simp only [Set.mem_setOf_eq] at hx ⊢
  obtain ⟨ha, hb, hc, hcop, habc, hsc, hsab, h1, hK', h2, hp⟩ := hx
  refine ⟨ha, hb, hc, hcop, habc, hsc, hsab, ?_, hK', ?_, hp⟩
  · have := A8ABC.pow_bound (A8ABC.one_le_radical (a * b * c)) hm hmε h1
    exact_mod_cast this
  · have := A8ABC.pow_bound2 (A8ABC.one_le_radical (a * b * c))
      (Nat.cast_nonneg (ABC.radical c)) hm hmε h2
    exact_mod_cast this
