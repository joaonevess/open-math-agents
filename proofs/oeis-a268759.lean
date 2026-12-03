import OMAStatements.S_oeis_a268759

namespace ZetaAux

open OMA.S_oeis_a268759

theorem band (n : ℕ) : ∀ (p : ℕ) (i l : Fin (n + 1)), i.val + p < l.val → (spinX n ^ p) i l = 0 := by
  intro p
  induction p with
  | zero =>
    intro i l h
    rw [pow_zero, Matrix.one_apply_ne]
    intro e
    subst e
    omega
  | succ p ih =>
    intro i l h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm : i.val + p < m.val
    · rw [ih i m hm, zero_mul]
    · have : spinX n m l = 0 := by
        unfold spinX
        have h1 : ¬ (m.val + 1 = l.val) := by omega
        have h2 : ¬ (l.val + 1 = m.val) := by omega
        simp [h1, h2]
      rw [this, mul_zero]

theorem entry (n : ℕ) : ∀ (p k : ℕ) (h : k + p ≤ n),
    (spinX n ^ p) ⟨k, by omega⟩ ⟨k + p, by omega⟩ =
      ((p.factorial : ℝ) / 2 ^ p) *
        Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) := by
  intro p
  induction p with
  | zero =>
    intro k h
    simp
  | succ p ih =>
    intro k h
    rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨k + p, by omega⟩ : Fin (n + 1))]
    · rw [ih k (by omega)]
      have hA : spinX n ⟨k + p, by omega⟩ ⟨k + (p + 1), by omega⟩
          = Real.sqrt (((k + p + 1 : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ)) / 2 := by
        unfold spinX
        rw [if_pos (show k + p + 1 = k + (p + 1) by omega)]
      rw [hA]
      have e1 : (k + p + 1) * (k + p).choose p = (k + p + 1).choose (p + 1) * (p + 1) :=
        Nat.add_one_mul_choose_eq (k + p) p
      have e2 : (n - k).choose (p + 1) * (p + 1) = (n - k).choose p * (n - (k + p)) := by
        rw [Nat.choose_succ_right_eq, Nat.sub_sub]
      have e1' : ((k : ℝ) + p + 1) * ((k + p).choose p : ℝ)
          = ((k + p + 1).choose (p + 1) : ℝ) * ((p : ℝ) + 1) := by exact_mod_cast e1
      have e2' : (((n - k).choose (p + 1) : ℕ) : ℝ) * ((p : ℝ) + 1)
          = (((n - k).choose p : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ) := by exact_mod_cast e2
      have hk : k + (p + 1) = k + p + 1 := by omega
      rw [hk]
      have key : Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ))
          * Real.sqrt (((k + p + 1 : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ))
          = ((p : ℝ) + 1) * Real.sqrt ((((k + p + 1).choose (p + 1) : ℕ) : ℝ)
              * (((n - k).choose (p + 1) : ℕ) : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity)]
        have : (((k + p).choose p : ℕ) : ℝ) * (((n - k).choose p : ℕ) : ℝ)
            * (((k + p + 1 : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ))
            = ((p : ℝ) + 1) ^ 2 * ((((k + p + 1).choose (p + 1) : ℕ) : ℝ)
              * (((n - k).choose (p + 1) : ℕ) : ℝ)) := by
          push_cast at e1' ⊢
          calc _ = (((k : ℝ) + p + 1) * ((k + p).choose p : ℝ))
                * ((((n - k).choose p : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ)) := by ring
            _ = (((k + p + 1).choose (p + 1) : ℝ) * ((p : ℝ) + 1))
                * ((((n - k).choose (p + 1) : ℕ) : ℝ) * ((p : ℝ) + 1)) := by rw [e1', e2']
            _ = _ := by ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      calc _ = (p.factorial : ℝ) / (2 ^ p * 2) *
            (Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ))
              * Real.sqrt (((k + p + 1 : ℕ) : ℝ) * ((n - (k + p) : ℕ) : ℝ))) := by ring
        _ = _ := by
          rw [key]
          push_cast
          ring
    · intro m _ hm
      by_cases hmp : k + p < m.val
      · rw [band n p ⟨k, by omega⟩ m hmp, zero_mul]
      · have : spinX n m ⟨k + (p + 1), by omega⟩ = 0 := by
          unfold spinX
          have hm' : m.val ≠ k + p := fun e => hm (Fin.ext e)
          have h1 : ¬ (m.val + 1 = k + (p + 1)) := by omega
          have h2 : ¬ (k + (p + 1) + 1 = m.val) := by omega
          simp [h1, h2]
        rw [this, mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_oeis_a268759.main := by
  intro n p k h
  exact ZetaAux.entry n p k h
