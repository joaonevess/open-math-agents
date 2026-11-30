import OMAReductions.R_Erdos962_erdos_962_R1_H2_R1
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos962_erdos_962_R1_H2_R1.H1 := by
  intro P hmono hP d hd
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (hP d hd)
  rw [eventually_atTop]
  refine ⟨max (2 ^ J0) 2, fun n hn r hr => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnJ : 2 ^ J0 ≤ n := le_trans (le_max_left _ _) hn
  have hk1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn2)
  have hJk : J0 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hnJ
  have hnlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hP' : P (2 ^ (Nat.log 2 n + 1)) r := hmono r hnlt.le hr
  have key := hJ0 (Nat.log 2 n + 1) (by omega) r hP'
  show Real.log r ≤ (Real.log n) ^ ((1 : ℝ) / 2 + 1 / (d : ℝ))
  set k := Nat.log 2 n with hk
  set L := Nat.log 2 r with hL
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by positivity
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set e : ℝ := (1 : ℝ) / 2 + 1 / (d : ℝ) with he
  have he0 : 0 ≤ e := by positivity
  -- Step 1: log r ≤ L + 1
  have hlog2 := Real.log_two_lt_d9
  have hlog2' := Real.log_two_gt_d9
  have hstep1 : Real.log r ≤ (L : ℝ) + 1 := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]; simp; positivity
    · have hrlt : r < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      have hrR : (r : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast hrlt
      have := Real.log_lt_log (by exact_mod_cast h0) hrR
      rw [Real.log_pow] at this
      push_cast at this
      nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  -- Step 2: L + 1 ≤ ((k+1)/4)^e
  set a : ℝ := (L : ℝ) + 1 with ha
  set b : ℝ := ((k : ℝ) + 1) / 4 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have keyR : (4 : ℝ) ^ (d + 2) * a ^ (2 * d) ≤ ((k : ℝ) + 1) ^ (d + 2) := by
    rw [ha]; exact_mod_cast key
  have hab : a ^ (2 * d) ≤ b ^ (d + 2) := by
    rw [hb, div_pow, le_div_iff₀ (by positivity)]
    linarith
  have hstep2 : a ≤ b ^ e := by
    have h2d : (2 * d) ≠ 0 := by omega
    calc a = (a ^ (2 * d)) ^ (((2 * d : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha0 h2d).symm
      _ ≤ (b ^ (d + 2)) ^ (((2 * d : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hab (by positivity)
      _ = b ^ e := by
        rw [← Real.rpow_natCast b (d + 2), ← Real.rpow_mul hb0]
        congr 1
        rw [he]
        push_cast
        field_simp
  -- Step 3: b ≤ log n
  have hstep3 : b ≤ Real.log n := by
    have hpow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpowR : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hpow
    have := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at this
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    rw [hb]
    nlinarith
  have hstep4 : b ^ e ≤ (Real.log n) ^ e := Real.rpow_le_rpow hb0 hstep3 he0
  linarith
