import OMAReductions.R_oeis_a078444_R2

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  have hb : 0 ≤ b := by linarith
  have hxy : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hx := Real.sq_sqrt ha.le
  have hy := Real.sq_sqrt hb
  rw [Real.sqrt_mul ha.le]
  have h0 : 0 ≤ Real.sqrt b - Real.sqrt a := by linarith
  have h1 : 0 ≤ 1 - (Real.sqrt b - Real.sqrt a) := by linarith
  nlinarith [mul_nonneg h0 h1]
