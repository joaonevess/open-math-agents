import OMAStatements.S_mo_369735

open OMA.S_mo_369735

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  have hodd : ∀ k, oddSum k = k * k := by
    intro k
    induction k with
    | zero => simp [oddSum]
    | succ k ih => simp only [oddSum] at ih ⊢; rw [Finset.sum_range_succ, ih]; ring
  refine ⟨fun n => ?_, fun n d => ?_⟩
  · unfold alg
    simp only [hodd]
    rw [Nat.findGreatest_eq_iff]
    refine ⟨Nat.sqrt_le_self n, fun _ => Nat.sqrt_le n, fun k hk _ hk2 => ?_⟩
    have := Nat.le_sqrt.mpr hk2
    omega
  · have h : Real.sqrt (n : ℝ) * (10 : ℝ) ^ d = Real.sqrt ((n * 100 ^ d : ℕ) : ℝ) := by
      push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg n)]
      congr 1
      rw [show (100 : ℝ) ^ d = (10 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact (Real.sqrt_sq (by positivity)).symm
    rw [h, Real.nat_floor_real_sqrt_eq_nat_sqrt]
