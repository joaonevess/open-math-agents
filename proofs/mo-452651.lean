import OMAStatements.S_mo_452651

namespace ZetaAux

theorem bessel (p q a : Fin 3 → ℝ) (hpq : p ⬝ᵥ q = 0) :
    (p ⬝ᵥ a) ^ 2 * (q ⬝ᵥ q) + (q ⬝ᵥ a) ^ 2 * (p ⬝ᵥ p) ≤ (p ⬝ᵥ p) * (q ⬝ᵥ q) * (a ⬝ᵥ a) := by
  simp only [dotProduct, Fin.sum_univ_three] at hpq ⊢
  have h0 : (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) *
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) -
      (p 0 * a 0 + p 1 * a 1 + p 2 * a 2) ^ 2 * (q 0 * q 0 + q 1 * q 1 + q 2 * q 2) -
      (q 0 * a 0 + q 1 * a 1 + q 2 * a 2) ^ 2 * (p 0 * p 0 + p 1 * p 1 + p 2 * p 2) -
      ((p 1 * q 2 - p 2 * q 1) * a 0 + (p 2 * q 0 - p 0 * q 2) * a 1 +
        (p 0 * q 1 - p 1 * q 0) * a 2) ^ 2 =
      (-(a 0 ^ 2 * p 0 * q 0) + a 0 ^ 2 * p 1 * q 1 + a 0 ^ 2 * p 2 * q 2
        - 2 * a 0 * a 1 * p 0 * q 1 - 2 * a 0 * a 1 * p 1 * q 0
        - 2 * a 0 * a 2 * p 0 * q 2 - 2 * a 0 * a 2 * p 2 * q 0
        + a 1 ^ 2 * p 0 * q 0 - a 1 ^ 2 * p 1 * q 1 + a 1 ^ 2 * p 2 * q 2
        - 2 * a 1 * a 2 * p 1 * q 2 - 2 * a 1 * a 2 * p 2 * q 1
        + a 2 ^ 2 * p 0 * q 0 + a 2 ^ 2 * p 1 * q 1 - a 2 ^ 2 * p 2 * q 2) *
      (p 0 * q 0 + p 1 * q 1 + p 2 * q 2) := by ring
  rw [hpq, mul_zero] at h0
  nlinarith [h0, sq_nonneg ((p 1 * q 2 - p 2 * q 1) * a 0 + (p 2 * q 0 - p 0 * q 2) * a 1 +
        (p 0 * q 1 - p 1 * q 0) * a 2)]

theorem bess2 (p q a : Fin 3 → ℝ) (hp : 0 < p ⬝ᵥ p) (hq : 0 < q ⬝ᵥ q) (hpq : p ⬝ᵥ q = 0)
    (ha : a ⬝ᵥ a = 1) :
    (((Real.sqrt (p ⬝ᵥ p))⁻¹ • p) ⬝ᵥ a) ^ 2 + (((Real.sqrt (q ⬝ᵥ q))⁻¹ • q) ⬝ᵥ a) ^ 2 ≤ 1 := by
  rw [smul_dotProduct, smul_dotProduct]
  simp only [smul_eq_mul]
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
  have h := bessel p q a hpq
  rw [ha, mul_one] at h
  have e : (p ⬝ᵥ p)⁻¹ * (p ⬝ᵥ a) ^ 2 + (q ⬝ᵥ q)⁻¹ * (q ⬝ᵥ a) ^ 2 =
      ((p ⬝ᵥ a) ^ 2 * (q ⬝ᵥ q) + (q ⬝ᵥ a) ^ 2 * (p ⬝ᵥ p)) / ((p ⬝ᵥ p) * (q ⬝ᵥ q)) := by
    field_simp
  rw [e, div_le_one (mul_pos hp hq)]
  exact h

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
theorem key : ∀ c0 : Fin 3, ∀ c1 : Fin 3, c0 ≠ c1 → ∀ c2 : Fin 3, c0 ≠ c2 → c1 ≠ c2 → ∀ c3 : Fin 3, c0 ≠ c3 → ∀ c4 : Fin 3, c0 ≠ c4 → c3 ≠ c4 → ∀ c5 : Fin 3, c1 ≠ c5 → ∀ c6 : Fin 3, c1 ≠ c6 → c5 ≠ c6 → ∀ c7 : Fin 3, c2 ≠ c7 → ∀ c8 : Fin 3, c2 ≠ c8 → c7 ≠ c8 → ∀ c9 : Fin 3, c4 ≠ c9 → c6 ≠ c9 → c8 ≠ c9 → ∀ c10 : Fin 3, c3 ≠ c10 → c6 ≠ c10 → c7 ≠ c10 → ∀ c11 : Fin 3, c4 ≠ c11 → c5 ≠ c11 → c7 ≠ c11 → ∀ c12 : Fin 3, c3 ≠ c12 → c5 ≠ c12 → c8 ≠ c12 → False := by decide

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_452651.main := by
  intro P hP a ha
  by_contra hcon
  push Not at hcon
  have hpos : ∀ i, 0 < P i ⬝ᵥ P i := by
    subst hP
    intro i
    fin_cases i <;> norm_num [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  choose col hcol0 using hcon
  have hcol : ∀ i k, P i ⬝ᵥ P k = 0 → col i ≠ col k := by
    intro i k hik hc
    have hi := hcol0 i
    have hk := hcol0 k
    rw [← hc] at hk
    have h1 := ZetaAux.bess2 (P i) (P k) (a (col i)) (hpos i) (hpos k) hik (ha _)
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 := pow_lt_pow_left₀ hi (by positivity) (two_ne_zero)
    have h4 := pow_lt_pow_left₀ hk (by positivity) (two_ne_zero)
    rw [sq_abs, h2] at h3 h4
    linarith
  subst hP
  exact ZetaAux.key (col 0) (col 1) (hcol 0 1 (by simp [dotProduct, Fin.sum_univ_three])) (col 2) (hcol 0 2 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 1 2 (by simp [dotProduct, Fin.sum_univ_three])) (col 3) (hcol 0 3 (by simp [dotProduct, Fin.sum_univ_three])) (col 4) (hcol 0 4 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 3 4 (by simp [dotProduct, Fin.sum_univ_three])) (col 5) (hcol 1 5 (by simp [dotProduct, Fin.sum_univ_three])) (col 6) (hcol 1 6 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 5 6 (by simp [dotProduct, Fin.sum_univ_three])) (col 7) (hcol 2 7 (by simp [dotProduct, Fin.sum_univ_three])) (col 8) (hcol 2 8 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 7 8 (by simp [dotProduct, Fin.sum_univ_three])) (col 9) (hcol 4 9 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 6 9 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 8 9 (by simp [dotProduct, Fin.sum_univ_three])) (col 10) (hcol 3 10 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 6 10 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 7 10 (by simp [dotProduct, Fin.sum_univ_three])) (col 11) (hcol 4 11 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 5 11 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 7 11 (by simp [dotProduct, Fin.sum_univ_three])) (col 12) (hcol 3 12 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 5 12 (by simp [dotProduct, Fin.sum_univ_three])) (hcol 8 12 (by simp [dotProduct, Fin.sum_univ_three]))
