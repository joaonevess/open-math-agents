import OMAStatements.S_mo_416182

namespace ZetaAux

open OMA.S_mo_416182

theorem toReal_det (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) := by
  have := (Int.castRingHom ℝ).map_det u
  simpa [toReal, RingHom.mapMatrix_apply] using this.symm

theorem gl_to_sl (N : ℕ) (a b : Mat ℝ) (ha : a.det = 1) (hb : b.det = 1)
    (h : glSame N a b) : slSame N a b := by
  obtain ⟨t, u, ht, hdet, hdvd, hbe⟩ := h
  have hdet' : b.det = t ^ 2 * (u.det : ℝ) := by
    rw [hbe, Matrix.det_smul, Matrix.det_mul, toReal_det, ha]
    simp
  have htpos : 0 < t ^ 2 := lt_of_le_of_ne (sq_nonneg t) (Ne.symm (pow_ne_zero 2 ht))
  have hu1 : u.det = 1 := by
    rcases hdet with h | h
    · exact h
    · exfalso
      rw [h] at hdet'
      push_cast at hdet'
      linarith
  have ht2 : t ^ 2 = 1 := by
    rw [hu1] at hdet'
    push_cast at hdet'
    linarith
  have hfac : (t - 1) * (t + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 hfac with h | h
  · have hteq : t = 1 := by linarith
    refine ⟨u, hu1, hdvd, ?_⟩
    rw [hbe, hteq, one_smul]
  · have hteq : t = -1 := by linarith
    refine ⟨-u, ?_, ?_, ?_⟩
    · rw [Matrix.det_neg, hu1]
      simp
    · simpa using hdvd
    · have : toReal (-u) = -toReal u := by
        ext i j
        simp [toReal]
      rw [hbe, this, neg_mul, hteq, neg_one_smul]

theorem sl_to_gl (N : ℕ) (a b : Mat ℝ) (h : slSame N a b) : glSame N a b := by
  obtain ⟨u, hdet, hdvd, hbe⟩ := h
  exact ⟨1, u, one_ne_zero, Or.inl hdet, hdvd, by rw [one_smul]; exact hbe⟩

theorem aux (N : ℕ) (b : Mat ℝ) (s : ℝ) (hs : 0 < s) (U : Mat ℤ)
    (hU : toReal U * toReal U = 1) (hdU : U.det = 1 ∨ U.det = -1) (hdiv : (N : ℤ) ∣ U 1 0)
    (hd : s ^ 2 = (U.det : ℝ) * b.det) :
    ∃ a : Mat ℝ, a.det = 1 ∧ glSame N a b := by
  refine ⟨s⁻¹ • (toReal U * b), ?_, s, U, hs.ne', hdU, hdiv, ?_⟩
  · rw [Matrix.det_smul, Matrix.det_mul, toReal_det]
    have hs0 : s ≠ 0 := hs.ne'
    simp only [Fintype.card_fin]
    rw [inv_pow, hd]
    have hne : (U.det : ℝ) * b.det ≠ 0 := by rw [← hd]; positivity
    field_simp
    exact div_self hne
  · rw [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      mul_inv_cancel₀ hs.ne', one_smul]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N _
  refine ⟨fun a b ha hb => ⟨ZetaAux.sl_to_gl N a b, ZetaAux.gl_to_sl N a b ha hb⟩, ?_⟩
  intro b hb
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · let U : OMA.S_mo_416182.Mat ℤ := !![1, 0; 0, -1]
    have hUdet : U.det = -1 := by
      simp [U, Matrix.det_fin_two]
    refine ZetaAux.aux N b (Real.sqrt (-b.det)) (Real.sqrt_pos.2 (by linarith)) U ?_ (Or.inr hUdet)
      (by simp [U]) ?_
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, OMA.S_mo_416182.toReal, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [hUdet, Real.sq_sqrt (by linarith)]
      push_cast
      ring
  · refine ZetaAux.aux N b (Real.sqrt b.det) (Real.sqrt_pos.2 hpos) 1 ?_ (Or.inl (by simp))
      (by simp) ?_
    · ext i j
      simp [OMA.S_mo_416182.toReal]
    · rw [Real.sq_sqrt hpos.le]
      simp
