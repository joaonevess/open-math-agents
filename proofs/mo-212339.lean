import OMAStatements.S_mo_212339

open OMA.S_mo_212339

theorem OMA.solution : type_of% @OMA.S_mo_212339.main := by
  intro d α hα
  refine ⟨2 ^ d * Real.exp (α ^ 2 / 12), by positivity, ?_⟩
  intro t ht x y z hxy
  unfold heatKernel
  have h4 : (4 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ d)⁻¹ := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [this, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) := by ring
    rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hK : Real.rpow (4 * Real.pi * (4 * t)) (-(d : ℝ) / 2)
      = ((2 : ℝ) ^ d)⁻¹ * Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) := by
    have e : 4 * Real.pi * (4 * t) = 4 * (4 * Real.pi * t) := by ring
    rw [e]
    show (4 * (4 * Real.pi * t)) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ d)⁻¹ * (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
    rw [Real.mul_rpow (by norm_num) (by positivity), h4]
  rw [hK]
  have hKpos : 0 < Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) := by
    show 0 < (4 * Real.pi * t) ^ (-(d : ℝ) / 2)
    positivity
  set Kt := Real.rpow (4 * Real.pi * t) (-(d : ℝ) / 2) with hKt
  -- key inequality
  set a := ‖x - z‖ with ha
  set b := ‖y - z‖ with hb
  have hb1 : a - α * Real.sqrt t ≤ b := by
    have h1 : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
      calc ‖x - z‖ = ‖(x - y) + (y - z)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    rw [norm_sub_rev x y] at h1
    linarith
  have hu : 0 ≤ α * Real.sqrt t := le_trans (norm_nonneg _) hxy
  have hu2 : (α * Real.sqrt t) ^ 2 = α ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht.le]
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hnum : 0 ≤ (4 / 3) * α ^ 2 * t - a ^ 2 + 4 * b ^ 2 := by
    rcases le_or_gt a (α * Real.sqrt t) with h | h
    · nlinarith [sq_nonneg b]
    · have hb2 : (a - α * Real.sqrt t) ^ 2 ≤ b ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) hb1
      nlinarith [sq_nonneg (a - 4 / 3 * (α * Real.sqrt t))]
  have hkey : -(b ^ 2) / (4 * t) ≤ α ^ 2 / 12 + -(a ^ 2) / (4 * (4 * t)) := by
    have e : α ^ 2 / 12 + -(a ^ 2) / (4 * (4 * t)) - (-(b ^ 2) / (4 * t))
        = ((4 / 3) * α ^ 2 * t - a ^ 2 + 4 * b ^ 2) / (16 * t) := by
      field_simp
      ring
    have : 0 ≤ ((4 / 3) * α ^ 2 * t - a ^ 2 + 4 * b ^ 2) / (16 * t) := by positivity
    linarith
  have hexp : Real.exp (-(b ^ 2) / (4 * t))
      ≤ Real.exp (α ^ 2 / 12) * Real.exp (-(a ^ 2) / (4 * (4 * t))) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hkey
  have hpow : (2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹ = 1 := by
    rw [mul_inv_cancel₀]; positivity
  calc Kt * Real.exp (-(b ^ 2) / (4 * t))
      ≤ Kt * (Real.exp (α ^ 2 / 12) * Real.exp (-(a ^ 2) / (4 * (4 * t)))) :=
        mul_le_mul_of_nonneg_left hexp hKpos.le
    _ = 2 ^ d * Real.exp (α ^ 2 / 12) * (((2 : ℝ) ^ d)⁻¹ * Kt * Real.exp (-(a ^ 2) / (4 * (4 * t)))) := by
        have : (2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹ = 1 := hpow
        calc _ = ((2 : ℝ) ^ d * ((2 : ℝ) ^ d)⁻¹) * (Kt * (Real.exp (α ^ 2 / 12) * Real.exp (-(a ^ 2) / (4 * (4 * t))))) := by rw [this, one_mul]
          _ = _ := by ring
