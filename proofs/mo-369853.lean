import OMAStatements.S_mo_369853

namespace ZetaAux369853

open Finset Nat

theorem term_le (a : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) (x p : ℕ) (hx : 0 < x) (hp : 0 < p) :
    ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
        (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ 2 * M := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  have h1 : ‖∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖ ≤ ((x / p : ℕ) : ℝ) * M := by
    calc ‖∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖ ≤ ∑ k ∈ Finset.Icc 1 (x / p), ‖a (p * k)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 (x / p), M := Finset.sum_le_sum fun k _ => hM _
      _ = ((x / p : ℕ) : ℝ) * M := by simp
  have h2 : ‖∑ k ∈ Finset.Icc 1 x, a k‖ ≤ (x : ℝ) * M := by
    calc ‖∑ k ∈ Finset.Icc 1 x, a k‖ ≤ ∑ k ∈ Finset.Icc 1 x, ‖a k‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 x, M := Finset.sum_le_sum fun k _ => hM _
      _ = (x : ℝ) * M := by simp
  have h3 : (p : ℝ) * ((x / p : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.mul_div_le x p
  refine (norm_sub_le _ _).trans ?_
  have e1 : ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖ ≤ M := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    calc (p : ℝ) / x * ‖∑ k ∈ Finset.Icc 1 (x / p), a (p * k)‖
        ≤ (p : ℝ) / x * (((x / p : ℕ) : ℝ) * M) := by gcongr
      _ = ((p : ℝ) * ((x / p : ℕ) : ℝ)) / x * M := by ring
      _ ≤ 1 * M := by
        gcongr
        rw [div_le_one hxR]; exact h3
      _ = M := one_mul M
  have e2 : ‖(1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖ ≤ M := by
    rw [norm_mul, norm_div, Complex.norm_natCast, norm_one]
    calc 1 / (x : ℝ) * ‖∑ k ∈ Finset.Icc 1 x, a k‖ ≤ 1 / (x : ℝ) * ((x : ℝ) * M) := by gcongr
      _ = M := by field_simp
  linarith

theorem sum_le_aux (a : ℕ → ℂ) (M : ℝ) (hM : ∀ n, ‖a n‖ ≤ M) (x Q : ℕ) (hx : 0 < x) :
    (∑ p ∈ Q.primesLE,
          ‖(p : ℂ) / (x : ℂ) * ∑ k ∈ Finset.Icc 1 (x / p), a (p * k) -
            (1 / (x : ℂ)) * ∑ k ∈ Finset.Icc 1 x, a k‖) ≤ 2 * M * (Nat.primeCounting Q : ℝ) := by
  calc _ ≤ ∑ p ∈ Q.primesLE, 2 * M := by
        apply Finset.sum_le_sum
        intro p hp
        exact term_le a M hM x p hx (Nat.prime_of_mem_primesLE hp).pos
    _ = 2 * M * (Nat.primeCounting Q : ℝ) := by
        rw [Finset.sum_const, Nat.primesLE_card_eq_primeCounting, nsmul_eq_mul]
        ring

theorem pi_bound (Q : ℕ) (hQ : 1 < Q) :
    (Nat.primeCounting Q : ℝ) ≤ Q * Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q := by
  have hQpos : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hs1 : 1 < Real.sqrt Q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hQpos
  have hls : 0 < Real.log (Real.sqrt Q) := Real.log_pos hs1
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Q.primesLE)
    (fun p : ℕ => (p : ℝ) ≤ Real.sqrt Q)
  have hA : ((Q.primesLE.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt Q).card : ℝ) ≤ Real.sqrt Q := by
    have hsub : (Q.primesLE.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt Q) ⊆
        Finset.Icc 1 ⌊Real.sqrt Q⌋₊ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_Icc]
      exact ⟨(Nat.prime_of_mem_primesLE hp.1).one_le, Nat.le_floor hp.2⟩
    calc ((Q.primesLE.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt Q).card : ℝ)
        ≤ (Finset.Icc 1 ⌊Real.sqrt Q⌋₊).card := by exact_mod_cast Finset.card_le_card hsub
      _ = ⌊Real.sqrt Q⌋₊ := by simp
      _ ≤ Real.sqrt Q := Nat.floor_le (Real.sqrt_nonneg _)
  have hB : ((Q.primesLE.filter fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q).card : ℝ) *
      Real.log (Real.sqrt Q) ≤ Real.log 4 * Q := by
    calc ((Q.primesLE.filter fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q).card : ℝ) *
          Real.log (Real.sqrt Q)
        = ∑ p ∈ Q.primesLE.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q),
            Real.log (Real.sqrt Q) := by simp
      _ ≤ ∑ p ∈ Q.primesLE.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q), Real.log p := by
          apply Finset.sum_le_sum
          intro p hp
          rw [Finset.mem_filter] at hp
          exact Real.log_le_log (by linarith) (le_of_lt (not_le.mp hp.2))
      _ ≤ ∑ p ∈ Q.primesLE, Real.log p := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact Real.log_natCast_nonneg p
      _ = Chebyshev.theta Q := (Chebyshev.theta_eq_sum_primesLE_log Q).symm
      _ ≤ Real.log 4 * Q := Chebyshev.theta_le_log4_mul_x (by positivity)
  have hB' : ((Q.primesLE.filter fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q).card : ℝ) ≤
      Q * Real.log 4 / Real.log (Real.sqrt Q) := by
    rw [le_div_iff₀ hls]
    linarith
  have hsplit' : ((Q.primesLE.card : ℕ) : ℝ) =
      ((Q.primesLE.filter fun p : ℕ => (p : ℝ) ≤ Real.sqrt Q).card : ℝ) +
      ((Q.primesLE.filter fun p : ℕ => ¬ (p : ℝ) ≤ Real.sqrt Q).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hsplit']
  linarith

end ZetaAux369853

theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  intro a M hM0 hM x Q hx hQ err
  have hS := ZetaAux369853.sum_le_aux a M hM x Q hx
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast (by omega : 0 < Q)
  have h1 : err ≤ 2 * M * ((Nat.primeCounting Q : ℝ) / Q) := by
    change _ / (Q : ℝ) ≤ _
    rw [div_le_iff₀ hQpos]
    calc _ ≤ 2 * M * (Nat.primeCounting Q : ℝ) := hS
      _ = 2 * M * ((Nat.primeCounting Q : ℝ) / Q) * Q := by field_simp
  refine ⟨h1, h1.trans ?_⟩
  have hp := ZetaAux369853.pi_bound Q hQ
  have : (Nat.primeCounting Q : ℝ) / Q ≤ Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q / Q := by
    rw [div_le_iff₀ hQpos]
    calc (Nat.primeCounting Q : ℝ) ≤ Q * Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q := hp
      _ = (Real.log 4 / Real.log (Real.sqrt Q) + Real.sqrt Q / Q) * Q := by field_simp
  gcongr
