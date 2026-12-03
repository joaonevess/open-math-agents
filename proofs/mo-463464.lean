import OMAStatements.S_mo_463464

namespace ZetaAux

open MeasureTheory

theorem rpow4 (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by exact_mod_cast Real.rpow_natCast x 4

theorem I2 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
  have h1 : ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-x ^ 2) := by
    rw [← integral_comp_abs (f := fun y : ℝ => y ^ 2 * Real.exp (-y ^ 2))]
    simp [sq_abs]
  have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
  simp only [Real.rpow_two] at h2
  have h3 : ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq] at h2
  rw [h1, h2]
  ring

theorem I4 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2) = 3 * Real.sqrt Real.pi / 4 := by
  have h1 : ∫ x : ℝ, x ^ 4 * Real.exp (-x ^ 2) =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ^ 4 * Real.exp (-x ^ 2) := by
    rw [← integral_comp_abs (f := fun y : ℝ => y ^ 4 * Real.exp (-y ^ 2))]
    have : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    simp [this, sq_abs]
  have h2 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 4) (by norm_num) (by norm_num)
  simp only [Real.rpow_two, rpow4] at h2
  have h3 : ((4 : ℝ) + 1) / 2 = 3 / 2 + 1 := by norm_num
  have h4 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h3, Real.Gamma_add_one (by norm_num), h4, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq] at h2
  rw [h1, h2]
  ring

theorem int0 : MeasureTheory.Integrable (fun x : ℝ => Real.exp (-x ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1)

theorem int2 : MeasureTheory.Integrable (fun x : ℝ => x ^ 2 * Real.exp (-x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1) (s := 2) (by norm_num)
  simpa [Real.rpow_two] using this

theorem int4 : MeasureTheory.Integrable (fun x : ℝ => x ^ 4 * Real.exp (-x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq (one_pos : (0 : ℝ) < 1) (s := 4) (by norm_num)
  simpa [rpow4] using this

end ZetaAux

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_463464.main := by
  have hk : OMA.S_mo_463464.normConst ^ 2 = 4 / (3 * Real.sqrt Real.pi) := by
    unfold OMA.S_mo_463464.normConst
    have hp : (Real.pi ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt Real.pi := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [div_pow, mul_pow, hp, Real.sq_sqrt (by norm_num)]
    norm_num
  have key : ∀ t : ℝ, (OMA.S_mo_463464.normConst * OMA.S_mo_463464.mexicanHat t) ^ 2 =
      OMA.S_mo_463464.normConst ^ 2 * (Real.exp (-t ^ 2) - 2 * (t ^ 2 * Real.exp (-t ^ 2)) +
        t ^ 4 * Real.exp (-t ^ 2)) := by
    intro t
    unfold OMA.S_mo_463464.mexicanHat
    have e : Real.exp (-t ^ 2 / 2) ^ 2 = Real.exp (-t ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have : (OMA.S_mo_463464.normConst * ((1 - t ^ 2) * Real.exp (-t ^ 2 / 2))) ^ 2 =
        OMA.S_mo_463464.normConst ^ 2 * ((1 - t ^ 2) ^ 2 * Real.exp (-t ^ 2 / 2) ^ 2) := by ring
    rw [this, e]
    ring
  have i2' : Integrable (fun x : ℝ => 2 * (x ^ 2 * Real.exp (-x ^ 2))) :=
    ZetaAux.int2.const_mul 2
  have i1 : Integrable (fun x : ℝ => Real.exp (-x ^ 2) - 2 * (x ^ 2 * Real.exp (-x ^ 2))) :=
    ZetaAux.int0.sub i2'
  simp_rw [key]
  rw [integral_const_mul, integral_add i1 ZetaAux.int4, integral_sub ZetaAux.int0 i2',
    integral_const_mul, ZetaAux.I2, ZetaAux.I4, hk]
  have h0 : ∫ x : ℝ, Real.exp (-x ^ 2) = Real.sqrt Real.pi := by
    have := integral_gaussian (1 : ℝ)
    simpa using this
  rw [h0]
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring
