import OMAReductions.R_Erdos852_erdos_852_parts_ii_R1_H1_R1

open Filter

namespace A5T852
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
end A5T852

open A5T852

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_ii_R1_H1_R1.H1 := by
  rintro ⟨C, K, hC, h⟩
  refine ⟨6 * C, by positivity, ?_⟩
  have t1 := Real.tendsto_log_atTop
  have t2 := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop ((2:ℝ) ^ K), eventually_ge_atTop (2:ℝ),
    t1.eventually_ge_atTop 2, t2.eventually_ge_atTop 4] with x hxK hx2 hl1 hl2 n hn H hH
  simp only [Function.comp] at hl2
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set N := ⌊x⌋₊ with hNdef
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x < N + 1 := Nat.lt_floor_add_one x
  have hnN : n ≤ N := Nat.le_floor hn.le
  have hN2K : 2 ^ K ≤ N := Nat.le_floor (by push_cast; exact hxK)
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set k := Nat.log 2 N + 1 with hkdef
  have hKk : K ≤ k := by have := Nat.le_log_of_pow_le (by norm_num) hN2K; omega
  have hNk : N < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) N
  have hb := h k hKk n (by omega) H hH
  set ℓ := Nat.log 2 k with hℓdef
  have hk_up : (k : ℝ) ≤ 3 * Real.log x := by
    have h1 := natlog_le N
    have h2 : Real.log N ≤ Real.log x := Real.log_le_log hNpos hNx
    rw [hkdef]; push_cast; linarith
  have hk_low : Real.log x / 2 ≤ k := by
    have h1 : (N : ℝ) < 2 ^ k := by exact_mod_cast hNk
    have h2 : Real.log N < k * Real.log 2 := by
      rw [← Real.log_pow]; exact Real.log_lt_log hNpos h1
    have h3 : x / 2 ≤ N := by linarith
    have h4 : Real.log (x / 2) ≤ Real.log N := Real.log_le_log (by positivity) h3
    rw [Real.log_div (by linarith) (by norm_num)] at h4
    have : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hℓ : Real.log (Real.log x) / 2 ≤ ℓ := by
    have h1 : (k : ℝ) < 2 ^ (ℓ + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
    have hkpos : (0 : ℝ) < k := by linarith
    have h2 : Real.log k < ((ℓ : ℝ) + 1) * Real.log 2 := by
      have := Real.log_lt_log hkpos h1
      rw [Real.log_pow] at this; push_cast at this; exact this
    have h3 : Real.log (Real.log x / 2) ≤ Real.log k := Real.log_le_log (by positivity) hk_low
    rw [Real.log_div (by linarith) (by norm_num)] at h3
    have : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith
  have hbR : (H : ℝ) * ℓ ≤ C * k := by exact_mod_cast hb
  have hLL : 0 < Real.log (Real.log x) := by linarith
  rw [le_div_iff₀ hLL]
  have hH0 : (0 : ℝ) ≤ H := by positivity
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  nlinarith [mul_le_mul_of_nonneg_left hℓ hH0, mul_le_mul_of_nonneg_left hk_up hCR.le]
