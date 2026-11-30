import OMAReductions.R_Erdos878_erdos_878_parts_vi_R1_H2_R1

open Filter

namespace A5T878

lemma natlog_le (n : ℕ) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : (2 : ℝ) ^ (Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hl := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hl
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

end A5T878

open A5T878

theorem OMA.solution : OMA.R_Erdos878_erdos_878_parts_vi_R1_H2_R1.H1 := by
  have t1 : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp t1
  have t3 : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log (k : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp t2
  filter_upwards [t1.eventually_ge_atTop 1, t2.eventually_ge_atTop 1,
    t3.eventually_ge_atTop 2] with k h1 h2 h3
  set y := Real.log (Real.log (k : ℝ))
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L1 := Nat.log 2 k
  set L2 := Nat.log 2 L1
  have hA : (L1 : ℝ) ≤ 2 * Real.log k := natlog_le k
  -- bound L2 ≤ 2 + 2 y
  have hB : (L2 : ℝ) ≤ 2 + 2 * y := by
    rcases Nat.eq_zero_or_pos L1 with h0 | hpos
    · have : L2 = 0 := by simp [L2, h0]
      rw [this]; simp; linarith
    have hL1 : (0 : ℝ) < L1 := by exact_mod_cast hpos
    have := natlog_le L1
    have hl : Real.log L1 ≤ Real.log (2 * Real.log k) := Real.log_le_log hL1 hA
    rw [Real.log_mul (by norm_num) (by linarith)] at hl
    linarith
  rcases Nat.eq_zero_or_pos L2 with h0 | hpos
  · rw [h0]; simp; linarith
  have hL2 : (0 : ℝ) < L2 := by exact_mod_cast hpos
  have h4 := natlog_le L2
  have hl : Real.log L2 ≤ Real.log (2 * (2 * y)) :=
    Real.log_le_log hL2 (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)] at hl
  linarith
