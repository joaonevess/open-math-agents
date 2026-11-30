import OMAReductions.R_Erdos693_erdos_693_R1_H1_R1

open Filter

namespace A5T693
lemma natlog_le (x : ℕ) (hx : 1 ≤ x) : (Nat.log 3 x : ℝ) ≤ Real.log x := by
  have h3 : (3 : ℝ) ^ (Nat.log 3 x) ≤ x := by exact_mod_cast Nat.pow_log_le_self 3 (by omega)
  have hl := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at hl
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have : (0 : ℝ) ≤ Nat.log 3 x := Nat.cast_nonneg _
  nlinarith
end A5T693

open A5T693

theorem OMA.solution : OMA.R_Erdos693_erdos_693_R1_H1_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
  obtain ⟨B, hB3, hBC, hB⟩ := hn
  refine ⟨B, hB3, ?_, fun m hBm hlt hle => ?_⟩
  · have h1 : ((B : ℕ) : ℝ) ≤ (((Nat.log 3 n) ^ C : ℕ) : ℝ) := by exact_mod_cast hBC
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (natlog_le n (by omega)) C)
  obtain ⟨t, rfl⟩ := hBm
  have h1 : (B + 1) * (n + 1) ≤ B * t :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mp (Nat.succ_le_of_lt hlt)
  obtain ⟨q, d, hq, hqn, hnd, hd, hlo, hhi⟩ := hB t h1 hle
  refine ⟨q, hq, hqn, ?_⟩
  have hdq1 : B * t / q < d := (Nat.div_lt_iff_lt_mul hq).mpr (by linarith [mul_comm q d])
  have hdq2 : d ≤ (B * t + B) / q := (Nat.le_div_iff_mul_le hq).mpr (by linarith [mul_comm q d])
  rw [max_lt_iff, lt_min_iff, lt_min_iff]
  omega
