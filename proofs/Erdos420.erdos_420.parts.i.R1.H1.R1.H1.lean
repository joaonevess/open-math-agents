import OMAReductions.R_Erdos420_erdos_420_parts_i_R1_H1_R1

open Filter

namespace A5T420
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

end A5T420

open A5T420

theorem OMA.solution : OMA.R_Erdos420_erdos_420_parts_i_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩
  refine ⟨A, ?_⟩
  filter_upwards [hA, eventually_ge_atTop 1] with x hx hx1
  obtain ⟨j, s, hj, hjA, hs, hsA, hdvd, hsq, hp⟩ := hx
  have hfl : (Nat.log 3 x) ^ A ≤ ⌊Real.log x ^ A⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (natlog_le x hx1) A
  have hsp : s * ((x + j) / s) = x + j := Nat.mul_div_cancel' hdvd
  refine ⟨(x + j) / s, s, hp, hs, ?_, hsA.trans hfl, by omega, by omega⟩
  by_contra hcon
  push Not at hcon
  have : s * ((x + j) / s) ≤ s * s := Nat.mul_le_mul_left _ hcon
  nlinarith
