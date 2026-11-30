import OMAReductions.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1
import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

theorem OMA.solution :
    OMA.R_Bugeaud08_problem_10_8_variants_exceptional_set_dimH_zero_R1_H1_R1.H2 := by
  intro A hA
  apply le_antisymm _ zero_le
  apply dimH_le
  intro d hd
  by_contra hd0
  push_neg at hd0
  have hdpos : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hd0)
  obtain ⟨C, hC⟩ := hA ((d : ℝ) / 2) (by positivity)
  choose J hJcard hJcover using hC
  have key : ∀ n : ℕ, ((J n).card : ℝ) * (((1 : ℝ) / 2) ^ n) ^ (d : ℝ) ≤ max C 0 := by
    intro n
    have hu1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hu0 : (0 : ℝ) < 2 ^ n := by positivity
    have e1 : ((1 : ℝ) / 2) ^ n = ((2 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
    have e2 : (2 : ℝ) ^ ((d : ℝ) / 2 * n) = ((2 : ℝ) ^ n) ^ ((d : ℝ) / 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hc := hJcard n
    rw [e2] at hc
    rw [e1, Real.inv_rpow hu0.le]
    have hpos : 0 < ((2 : ℝ) ^ n) ^ (d : ℝ) := by positivity
    have hmono : ((2 : ℝ) ^ n) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ n) ^ (d : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have hC0 : 0 ≤ C := by
      have h0 : (0 : ℝ) ≤ (J n).card := Nat.cast_nonneg _
      have hp : 0 < ((2 : ℝ) ^ n) ^ ((d : ℝ) / 2) := by positivity
      by_contra hneg
      push_neg at hneg
      nlinarith
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]
    calc ((J n).card : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ ((d : ℝ) / 2) := hc
      _ ≤ C * ((2 : ℝ) ^ n) ^ (d : ℝ) := mul_le_mul_of_nonneg_left hmono hC0
      _ ≤ max C 0 * ((2 : ℝ) ^ n) ^ (d : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
  have e3 : ∀ (n : ℕ) (i : ℤ), Metric.ediam (Icc ((i : ℝ) / 2 ^ n) (((i : ℝ) + 1) / 2 ^ n)) =
      ENNReal.ofReal (((1 : ℝ) / 2) ^ n) := by
    intro n i
    rw [Real.ediam_Icc, ← sub_div, add_sub_cancel_left, one_div_pow]
  have hsum : ∀ n : ℕ, ∑ i : J n, Metric.ediam (Icc (((i : ℤ) : ℝ) / 2 ^ n)
      ((((i : ℤ) : ℝ) + 1) / 2 ^ n)) ^ (d : ℝ) ≤ ENNReal.ofReal (max C 0) := by
    intro n
    simp only [e3]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (key n)
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal (((1 : ℝ) / 2) ^ n)) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    rwa [ENNReal.ofReal_zero] at this
  have hle := MeasureTheory.Measure.hausdorffMeasure_le_liminf_sum (ι := fun n : ℕ => (J n : Type)) (d : ℝ) A
    (l := atTop) (fun n : ℕ => ENNReal.ofReal (((1 : ℝ) / 2) ^ n)) hr
    (fun n i => Icc (((i : ℤ) : ℝ) / 2 ^ n) ((((i : ℤ) : ℝ) + 1) / 2 ^ n))
    (Eventually.of_forall fun n i => le_of_eq (e3 n i))
    (Eventually.of_forall fun n ξ hξ => by
      obtain ⟨m, hm, h1, h2⟩ := hJcover n ξ hξ
      exact mem_iUnion.mpr ⟨⟨m, hm⟩, h1, h2⟩)
  have hlim : liminf (fun n : ℕ => ∑ i : J n, Metric.ediam (Icc (((i : ℤ) : ℝ) / 2 ^ n)
      ((((i : ℤ) : ℝ) + 1) / 2 ^ n)) ^ (d : ℝ)) atTop ≤ ENNReal.ofReal (max C 0) :=
    liminf_le_of_frequently_le' (Frequently.of_forall hsum)
  have := lt_of_le_of_lt (hle.trans hlim) ENNReal.ofReal_lt_top
  rw [hd] at this
  exact lt_irrefl _ this
