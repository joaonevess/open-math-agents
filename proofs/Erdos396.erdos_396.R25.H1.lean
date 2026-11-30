import OMAReductions.R_Erdos396_erdos_396_R25

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R25.H1
  have hA : ∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial := by
    intro n m hm
    rw [mul_comm]
    exact Nat.factorial_mul_descFactorial hm
  have hB : ∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    intro n
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at this
  refine ⟨hA, hB, fun k n hkn => ⟨?_, fun p => ?_⟩⟩
  · have e1 := hA n (k + 1) hkn
    have e2 := hB n
    have hpos : (n - (k + 1)).factorial * n.factorial ^ 2 ≠ 0 := by positivity
    rw [← mul_dvd_mul_iff_right hpos]
    have l : n.descFactorial (k + 1) * ((n - (k + 1)).factorial * n.factorial ^ 2) =
        n.factorial ^ 3 := by
      calc n.descFactorial (k + 1) * ((n - (k + 1)).factorial * n.factorial ^ 2)
          = (n.descFactorial (k + 1) * (n - (k + 1)).factorial) * n.factorial ^ 2 := by ring
        _ = n.factorial ^ 3 := by rw [e1]; ring
    have r : n.centralBinom * ((n - (k + 1)).factorial * n.factorial ^ 2) =
        (2 * n).factorial * (n - (k + 1)).factorial := by
      calc n.centralBinom * ((n - (k + 1)).factorial * n.factorial ^ 2)
          = (n.centralBinom * n.factorial * n.factorial) * (n - (k + 1)).factorial := by ring
        _ = (2 * n).factorial * (n - (k + 1)).factorial := by rw [e2]
    rw [l, r]
  · have e1 := hA n (k + 1) hkn
    have e2 := hB n
    have hD : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hcb : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    have f1 : n.factorial.factorization p =
        (n.descFactorial (k + 1)).factorization p + ((n - (k + 1)).factorial).factorization p := by
      rw [← e1, Nat.factorization_mul hD (Nat.factorial_ne_zero _), Finsupp.add_apply]
    have f2 : ((2 * n).factorial).factorization p =
        (n.centralBinom).factorization p + n.factorial.factorization p +
          n.factorial.factorization p := by
      rw [← e2, Nat.factorization_mul (mul_ne_zero hcb (Nat.factorial_ne_zero n))
        (Nat.factorial_ne_zero _), Nat.factorization_mul hcb (Nat.factorial_ne_zero _)]
      simp only [Finsupp.add_apply]
    omega
