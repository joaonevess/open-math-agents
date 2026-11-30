import OMAReductions.R_oeis_a091666_R1

namespace A7A091666

theorem pi_lower (k : ℕ) (hk : 17 ≤ k) :
    (k : ℝ) / (3 * Real.log (k : ℝ)) ≤ (Nat.primeCounting k : ℝ) := by
  have hkr : (17:ℝ) ≤ k := by exact_mod_cast hk
  have hlogk : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
  have hpi := Chebyshev.pi_ge k
  have hl2 := Real.log_two_gt_d9
  have hc0 : (0.3598:ℝ) ≤ Real.log 2 - 1 / 3 := by norm_num at hl2 ⊢; linarith
  have hck : 0 ≤ (Real.log 2 - 1 / 3) * (k:ℝ) := by
    apply mul_nonneg _ (by positivity)
    linarith
  have hexp : (k:ℝ) + 1 ≤ Real.exp ((Real.log 2 - 1 / 3) * k) := by
    have h := Real.quadratic_le_exp_of_nonneg hck
    have h1 : (0.3598:ℝ) * k ≤ (Real.log 2 - 1 / 3) * k :=
      mul_le_mul_of_nonneg_right hc0 (by positivity)
    have h2 : ((0.3598:ℝ) * k) ^ 2 ≤ ((Real.log 2 - 1 / 3) * k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (17:ℝ) * k ≤ k * k := mul_le_mul_of_nonneg_right hkr (by positivity)
    norm_num at h1 h2 ⊢
    nlinarith
  have hlog : Real.log ((k:ℝ) + 1) ≤ (Real.log 2 - 1 / 3) * k :=
    calc Real.log ((k:ℝ) + 1) ≤ Real.log (Real.exp ((Real.log 2 - 1 / 3) * k)) :=
          Real.log_le_log (by positivity) hexp
      _ = (Real.log 2 - 1 / 3) * k := Real.log_exp _
  have key : (k:ℝ) / 3 ≤ k * Real.log 2 - Real.log ((k:ℝ) + 1) := by linarith
  calc (k:ℝ) / (3 * Real.log k) = ((k:ℝ) / 3) / Real.log k := by rw [div_div]
    _ ≤ (k * Real.log 2 - Real.log ((k:ℝ) + 1)) / Real.log k :=
        div_le_div_of_nonneg_right key hlogk.le
    _ ≤ _ := hpi

theorem pc_nth (m : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime m) = m + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting',
    Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime _)]

end A7A091666

open OMA.S_oeis_a091666 in
theorem OMA.solution : OMA.R_oeis_a091666_R1.H2 := by
  refine ⟨3, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 36] with n hn
  have hpc : Nat.primeCounting (primeAt n) = n := by
    unfold primeAt
    rw [A7A091666.pc_nth]
    omega
  have hge : n + 1 ≤ primeAt n := by
    unfold primeAt
    have := Nat.add_two_le_nth_prime (n - 1)
    omega
  have h17 : 17 ≤ primeAt n := by omega
  have key := A7A091666.pi_lower (primeAt n) h17
  rw [hpc] at key
  set N : ℝ := (primeAt n : ℝ) with hN
  have hN17 : (17:ℝ) ≤ N := by rw [hN]; exact_mod_cast h17
  have hn36 : (36:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  set s := Real.sqrt N with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hss : s * s = N := Real.mul_self_sqrt (by linarith)
  have hlogs : Real.log N = 2 * Real.log s := by
    rw [hs, Real.log_sqrt (by linarith)]
    ring
  have hlogs_le : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hlogN_le : Real.log N ≤ 2 * s := by linarith
  have h1 : N ≤ 3 * Real.log N * n := by
    have h3 : 0 < 3 * Real.log N := by positivity
    rw [div_le_iff₀ h3] at key
    linarith
  have h2 : N ≤ 6 * s * n := by
    have : 3 * Real.log N * n ≤ 3 * (2 * s) * n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    linarith
  have h3 : s ≤ 6 * n := by
    rw [← hss] at h2
    nlinarith
  have h4 : N ≤ 36 * (n:ℝ) ^ 2 := by
    rw [← hss]
    nlinarith
  have hnpos : (0:ℝ) < n := by linarith
  calc Real.log N ≤ Real.log (36 * (n:ℝ) ^ 2) := Real.log_le_log (by linarith) h4
    _ = Real.log 36 + 2 * Real.log n := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring
    _ ≤ 3 * Real.log n := by
        have : Real.log 36 ≤ Real.log n := Real.log_le_log (by norm_num) hn36
        linarith
