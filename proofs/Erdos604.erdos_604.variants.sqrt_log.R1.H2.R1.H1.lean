import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1
import Mathlib

open Filter
open scoped EuclideanGeometry Finset

namespace A9Erdos604

theorem sum_inv_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) :
    ∑ y ∈ s, (((s.filter (fun z => g z = g y)).card : ℝ))⁻¹ = (s.image g).card := by
  have h := Finset.sum_comp (s := s) (fun b => (((s.filter (fun z => g z = b)).card : ℝ))⁻¹) g
  beta_reduce at h
  rw [h, Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  have hpos' : 0 < (s.filter (fun z => g z = g a)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hpos : (0 : ℝ) < (s.filter (fun z => g z = g a)).card := by exact_mod_cast hpos'
  rw [nsmul_eq_mul, Nat.cast_one, mul_inv_cancel₀ hpos.ne']

end A9Erdos604

open Classical in
theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  rintro P ⟨A, hA, hev⟩
  have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine ⟨1 / (3 * A), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 3] with n hn hn3 B hPB hcond
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
    have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have hL0 : (0 : ℝ) ≤ ((Nat.log 2 n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hlogn1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  have hcond' : ∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
      2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n := by
    intro x hx
    refine le_trans (Nat.mul_le_mul_left 2 (Finset.card_le_card
      (Finset.monotone_filter_right _ ?_))) (hcond x hx)
    intro y _ hy
    have h1 : (2 : ℝ) * (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ) ^ 2 ≤
        ((Nat.log 2 n : ℕ) : ℝ) := by exact_mod_cast hy
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hlog2.le)]
  have key := hn B hPB hcond'
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card := ⟨_, rfl⟩
  rw [← hS] at key
  have hsum : (∑ x ∈ B, ∑ y ∈ B.erase x,
      (((B.erase x).filter (fun z => dist z x = dist y x)).card : ℝ)⁻¹) = (S : ℝ) := by
    rw [hS, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact A9Erdos604.sum_inv_fiber (B.erase x) (fun y => dist y x)
  rw [hsum]
  have hs : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt (Real.log n) ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  have keyR : (n : ℝ) ^ 4 ≤ A * (((Nat.log 2 n : ℕ) : ℝ) + 1) * (S : ℝ) ^ 2 := by
    exact_mod_cast key
  have hL3 : ((Nat.log 2 n : ℕ) : ℝ) + 1 ≤ 3 * Real.log n := by
    nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hlog2.le)]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  have h4 : ((n : ℝ) ^ 2) ^ 2 ≤ (3 * A * S * Real.sqrt (Real.log n)) ^ 2 := by
    have h5 : (n : ℝ) ^ 4 ≤ A * (3 * Real.log n) * (S : ℝ) ^ 2 := le_trans keyR
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 (by positivity)) (by positivity))
    calc ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
      _ ≤ A * (3 * Real.log n) * (S : ℝ) ^ 2 := h5
      _ ≤ 9 * A ^ 2 * Real.log n * (S : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ A)
          (by linarith : (0 : ℝ) ≤ Real.log n)) (sq_nonneg (S : ℝ)))
          (by linarith : (0 : ℝ) ≤ 9 * A - 3)]
      _ = (3 * A * S * Real.sqrt (Real.log n)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hss]; ring
  have h2 : (n : ℝ) ^ 2 ≤ 3 * A * S * Real.sqrt (Real.log n) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h4
  rw [div_le_iff₀ hs]
  calc 1 / (3 * (A : ℝ)) * (n : ℝ) ^ 2 ≤ 1 / (3 * A) * (3 * A * S * Real.sqrt (Real.log n)) := by
        gcongr
    _ = S * Real.sqrt (Real.log n) := by field_simp
