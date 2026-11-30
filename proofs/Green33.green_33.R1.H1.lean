import OMAReductions.R_Green33_green_33_R1

open scoped Pointwise

theorem OMA.solution : OMA.R_Green33_green_33_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨q, hq, A, hA, hk'⟩ := h (k + 1) (by omega) a
  refine ⟨q, (PNat.coe_le_coe _ _).mp hq, A, hA, ?_⟩
  have h1 : ((k:ℝ) + 1) * |(A.card : ℝ) ^ 2 - 2 * ((q : ℕ) : ℝ)| ≤ ((q : ℕ) : ℝ) := by
    exact_mod_cast hk'
  have hQ : (0:ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
  set Q : ℝ := ((q : ℕ) : ℝ) with hQdef
  set c : ℝ := (A.card : ℝ) with hcdef
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hs2 : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hr : 1 ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set s := Real.sqrt Q with hsdef
  set r := Real.sqrt 2 with hrdef
  have hc : 0 ≤ c := Nat.cast_nonneg _
  have hpos : 0 < c + r * s := by nlinarith
  have e1 : |c - r * s| * (c + r * s) = |c ^ 2 - 2 * Q| := by
    rw [show c ^ 2 - 2 * Q = (c - r * s) * (c + r * s) by rw [← hs2, ← hr2]; ring, abs_mul,
      abs_of_pos hpos]
  have e2 : |c - r * s| * (r * s) ≤ |c ^ 2 - 2 * Q| := by
    rw [← e1]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hk0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have e3 : |c - r * s| * (r * s) * ((k:ℝ) + 1) ≤ Q := by nlinarith
  have e4 : |c - r * s| * r * ((k:ℝ) + 1) ≤ s := by
    have : (|c - r * s| * r * ((k:ℝ) + 1)) * s ≤ s * s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have e5 : |c - r * s| * ((k:ℝ) + 1) ≤ s := by nlinarith [abs_nonneg (c - r * s)]
  have hk2 : 1 < ε * ((k:ℝ) + 1) := by rwa [div_lt_iff₀ hk0] at hk
  have e6 : |c - r * s| < ε * s := by nlinarith [abs_nonneg (c - r * s)]
  have e7 : c / s - r = (c - r * s) / s := by field_simp
  rw [e7, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact e6
