import OMAStatements.S_mo_85966

theorem OMA.solution : type_of% @OMA.S_mo_85966.main := by
  intro p _ f x n hunit hdiv
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x (-(f.eval x * ↑(hunit.unit⁻¹)))
  have hu : f.derivative.eval x * ↑(hunit.unit⁻¹) = 1 := by
    have h1 : ((hunit.unit * hunit.unit⁻¹ : (PadicInt p)ˣ) : PadicInt p) = 1 := by simp
    rw [Units.val_mul, IsUnit.unit_spec] at h1
    exact h1
  have h0 : f.eval x + f.derivative.eval x * (-(f.eval x * ↑(hunit.unit⁻¹))) = 0 := by
    have : f.derivative.eval x * (-(f.eval x * ↑(hunit.unit⁻¹))) = -(f.eval x * (f.derivative.eval x * ↑(hunit.unit⁻¹))) := by ring
    rw [this, hu]; ring
  have hy : (p : PadicInt p) ^ n ∣ -(f.eval x * ↑(hunit.unit⁻¹)) :=
    (dvd_neg).mpr (dvd_mul_of_dvd_left hdiv _)
  have hy2 : (p : PadicInt p) ^ (2 * n) ∣ (-(f.eval x * ↑(hunit.unit⁻¹))) ^ 2 := by
    rw [two_mul, pow_add]
    have := pow_dvd_pow_of_dvd hy 2
    rw [← pow_mul, mul_comm n 2] at this
    simpa [pow_mul, sq] using mul_dvd_mul hy hy
  rw [sub_eq_add_neg, hk, h0, zero_add]
  exact dvd_mul_of_dvd_right hy2 _

