import OMAStatements.S_mo_181449

theorem OMA.solution : type_of% @OMA.S_mo_181449.main := by
  intro d f hd
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := f) (n := d + 1)
    (by omega)) (-1)
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ', Pi.zero_apply] at h0
  have h1 : f.eval (-1) = ∑ k ∈ Finset.range (d + 1),
        ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) := by
    have sgn : ∀ k ∈ Finset.range (d + 1), ((-1 : ℂ) ^ (d - k)) =
        (-1) ^ d * (-1) ^ k := by
      intro k hk
      have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
      have e : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
      rw [show k + m - k = m by omega, pow_add]
      linear_combination (-(-1 : ℂ) ^ m) * e
    have h0' : ∑ k ∈ Finset.range (d + 1), (-1 : ℂ) ^ d * (((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ))
        + (-1) ^ (d + 1) * f.eval (-1) = 0 := by
      refine Eq.trans ?_ h0
      congr 1
      · apply Finset.sum_congr rfl
        intro k hk
        rw [zsmul_eq_mul]
        push_cast
        rw [sgn k hk]
        have e : (-1 : ℂ) + ((k + 1 : ℕ) • (1 : ℂ)) = (k : ℂ) := by
          rw [nsmul_eq_mul]; push_cast; ring
        rw [e]
        ring
      · simp
    rw [← Finset.mul_sum] at h0'
    have hne : ((-1 : ℂ) ^ d) ≠ 0 := by simp
    have : (-1 : ℂ) ^ d * (∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ) - f.eval (-1)) = 0 := by
      rw [pow_succ] at h0'
      linear_combination h0'
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hne
    · exact (sub_eq_zero.mp h).symm
  refine ⟨h1, ?_⟩
  intro M hM
  have hsum : ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) = 2 ^ (d + 1) - 1 := by
    have := Nat.sum_range_choose (d + 1)
    rw [Finset.sum_range_succ'] at this
    simp only [Nat.choose_zero_right] at this
    have h2 : ((∑ k ∈ Finset.range (d + 1), (d + 1).choose (k + 1) : ℕ) : ℝ) + 1 = 2 ^ (d + 1) := by
      exact_mod_cast this
    push_cast at h2
    linarith
  rw [h1]
  calc ‖∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖
      ≤ ∑ k ∈ Finset.range (d + 1), ‖((d + 1).choose (k + 1) : ℂ) * (-1) ^ k * f.eval (k : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (d + 1), ((d + 1).choose (k + 1) : ℝ) * M := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hM k (by have := Finset.mem_range.mp hk; omega)) (by positivity)
    _ = (2 ^ (d + 1) - 1) * M := by rw [← Finset.sum_mul, hsum]
