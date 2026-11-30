import OMAReductions.R_oeis_a247225_R2

namespace A7A247225

open OMA.S_oeis_a247225

theorem next_eq (l : List ℕ) (m : ℕ)
    (h1 : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧ Nat.gcd m (l.getD 0 0 * l.getD 1 0) = 1)
    (h2 : ∀ j < m, ¬ (0 < j ∧ j ∉ l ∧ 1 < Nat.gcd j (l.getD 2 0) ∧
      Nat.gcd j (l.getD 0 0 * l.getD 1 0) = 1)) :
    next l = m := by
  unfold next
  apply le_antisymm (Nat.sInf_le h1)
  apply le_csInf ⟨m, h1⟩
  intro b hb
  by_contra hlt
  exact h2 b (by omega) hb

def P (l : List ℕ) : Prop :=
  Even (l.getD 2 0) →
    ∀ o : ℕ, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      Nat.Coprime o (l.getD 0 0 * l.getD 1 0) →
      ∃ e : ℕ, 0 < e ∧ Even e ∧ e < o ∧ e ∉ l ∧
        Nat.Coprime e (l.getD 0 0 * l.getD 1 0)

theorem gen (l : List ℕ) (E : ℕ)
    (hE : 0 < E ∧ Even E ∧ E ∉ l ∧ Nat.Coprime E (l.getD 0 0 * l.getD 1 0))
    (hsmall : ∀ o < E + 1, Odd o → o ∉ l → 1 < Nat.gcd o (l.getD 2 0) →
      Nat.Coprime o (l.getD 0 0 * l.getD 1 0) → False) : P l := by
  intro _ o ho hl hg hc
  by_cases h : o ≤ E
  · exact (hsmall o (by omega) ho hl hg hc).elim
  · exact ⟨E, hE.1, hE.2.1, by omega, hE.2.2.1, hE.2.2.2⟩

theorem t0 : terms 0 = [5, 3, 2, 1] := rfl

theorem t1 : terms 1 = [4, 5, 3, 2, 1] := by
  show next (terms 0) :: terms 0 = _
  rw [t0, next_eq _ 4 (by decide) (by decide)]

theorem t2 : terms 2 = [9, 4, 5, 3, 2, 1] := by
  show next (terms 1) :: terms 1 = _
  rw [t1, next_eq _ 9 (by decide) (by decide)]

theorem t3 : terms 3 = [25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 2) :: terms 2 = _
  rw [t2, next_eq _ 25 (by decide) (by decide)]

theorem t4 : terms 4 = [8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 3) :: terms 3 = _
  rw [t3, next_eq _ 8 (by decide) (by decide)]

theorem t5 : terms 5 = [21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 4) :: terms 4 = _
  rw [t4, next_eq _ 21 (by decide) (by decide)]

theorem t6 : terms 6 = [55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 5) :: terms 5 = _
  rw [t5, next_eq _ 55 (by decide) (by decide)]

theorem t7 : terms 7 = [16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 6) :: terms 6 = _
  rw [t6, next_eq _ 16 (by decide) (by decide)]

theorem t8 : terms 8 = [7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 7) :: terms 7 = _
  rw [t7, next_eq _ 7 (by decide) (by decide)]

theorem t9 : terms 9 = [11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 8) :: terms 8 = _
  rw [t8, next_eq _ 11 (by decide) (by decide)]

theorem t10 : terms 10 = [6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 9) :: terms 9 = _
  rw [t9, next_eq _ 6 (by decide) (by decide)]

theorem t11 : terms 11 = [35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 10) :: terms 10 = _
  rw [t10, next_eq _ 35 (by decide) (by decide)]

theorem t12 : terms 12 = [121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 11) :: terms 11 = _
  rw [t11, next_eq _ 121 (by decide) (by decide)]

theorem t13 : terms 13 = [12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 12) :: terms 12 = _
  rw [t12, next_eq _ 12 (by decide) (by decide)]

theorem t14 : terms 14 = [49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 13) :: terms 13 = _
  rw [t13, next_eq _ 49 (by decide) (by decide)]

theorem t15 : terms 15 = [143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 14) :: terms 14 = _
  rw [t14, next_eq _ 143 (by decide) (by decide)]

theorem t16 : terms 16 = [10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 15) :: terms 15 = _
  rw [t15, next_eq _ 10 (by decide) (by decide)]

theorem t17 : terms 17 = [63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 16) :: terms 16 = _
  rw [t16, next_eq _ 63 (by decide) (by decide)]

theorem t18 : terms 18 = [13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 17) :: terms 17 = _
  rw [t17, next_eq _ 13 (by decide) (by decide)]

theorem t19 : terms 19 = [20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 18) :: terms 18 = _
  rw [t18, next_eq _ 20 (by decide) (by decide)]

theorem t20 : terms 20 = [27, 20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 19) :: terms 19 = _
  rw [t19, next_eq _ 27 (by decide) (by decide)]

theorem t21 : terms 21 = [91, 27, 20, 13, 63, 10, 143, 49, 12, 121, 35, 6, 11, 7, 16, 55, 21, 8, 25, 9, 4, 5, 3, 2, 1] := by
  show next (terms 20) :: terms 20 = _
  rw [t20, next_eq _ 91 (by decide) (by decide)]

theorem key : ∀ r < 8, P (terms (3 * r)) := by
  intro r hr
  interval_cases r
  · show P (terms 0)
    rw [t0]
    exact gen _ 4 (by decide) (by decide)
  · show P (terms 3)
    rw [t3]
    exact gen _ 8 (by decide) (by decide)
  · show P (terms 6)
    rw [t6]
    exact gen _ 16 (by decide) (by decide)
  · show P (terms 9)
    rw [t9]
    exact gen _ 6 (by decide) (by decide)
  · show P (terms 12)
    rw [t12]
    exact gen _ 12 (by decide) (by decide)
  · show P (terms 15)
    rw [t15]
    exact gen _ 10 (by decide) (by decide)
  · show P (terms 18)
    rw [t18]
    exact gen _ 20 (by decide) (by decide)
  · show P (terms 21)
    rw [t21]
    exact gen _ 22 (by decide) (by decide)

end A7A247225

theorem OMA.solution : OMA.R_oeis_a247225_R2.H2 := by
  intro r hr
  exact A7A247225.key r hr
