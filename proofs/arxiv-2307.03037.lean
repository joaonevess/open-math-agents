import OMAStatements.S_arxiv_2307_03037

theorem A8Aux.val_pow (p : ℕ) [Fact p.Prime] (i : ℕ) :
    (p - 1) * padicValNat p (p ^ i).factorial + 1 = p ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : padicValNat p (p ^ (i + 1)).factorial = padicValNat p (p ^ i).factorial + p ^ i := by
      rw [pow_succ', padicValNat_factorial_mul]
    rw [h1, mul_add]
    have hp := (Fact.out : p.Prime).two_le
    have : p ^ (i + 1) = (p - 1) * p ^ i + p ^ i := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_03037.main := by
  intro p hp
  have := Fact.mk hp
  have hv1 : padicValNat p p.factorial = 1 := by
    have := padicValNat_factorial_mul (p := p) 1
    simpa using this
  refine ⟨fun i => ?_, fun j hj2 hjp => ?_⟩
  · have hn : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hU := Nat.uniformBell_mul_eq p hn
    have hdiv := Nat.uniformBell_eq_div p hn
    have e : p * p ^ i = p ^ (i + 1) := (pow_succ' p i).symm
    rw [e] at hU hdiv
    have hdvd : (p ^ i).factorial ^ p * p.factorial ∣ (p ^ (i + 1)).factorial :=
      ⟨Nat.uniformBell p (p ^ i), by rw [← hU]; ring⟩
    refine ⟨hdvd, ?_⟩
    rw [← hdiv]
    have hU0 : Nat.uniformBell p (p ^ i) ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul] at hU
      exact (Nat.factorial_ne_zero _) hU.symm
    have hX : ((p ^ i).factorial) ^ p ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
    have hv : padicValNat p ((p ^ (i + 1)).factorial) = padicValNat p (Nat.uniformBell p (p ^ i))
        + p * padicValNat p (p ^ i).factorial + 1 := by
      rw [← hU, padicValNat.mul (mul_ne_zero hU0 hX) (Nat.factorial_ne_zero _),
        padicValNat.mul hU0 hX, padicValNat.pow _ _, hv1]
    have hw : padicValNat p ((p ^ (i + 1)).factorial) = padicValNat p (p ^ i).factorial + p ^ i := by
      rw [pow_succ', padicValNat_factorial_mul]
    have hval := A8Aux.val_pow p i
    have hpa : p * padicValNat p (p ^ i).factorial =
        (p - 1) * padicValNat p (p ^ i).factorial + padicValNat p (p ^ i).factorial := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    have hU1 : padicValNat p (Nat.uniformBell p (p ^ i)) = 0 := by omega
    intro hdvd'
    have := one_le_padicValNat_of_dvd hU0 hdvd'
    omega
  · have hj0 : j ≠ 0 := by omega
    have hU := Nat.uniformBell_mul_eq p hj0
    have hdiv := Nat.uniformBell_eq_div p hj0
    rw [mul_comm p j] at hU hdiv
    have hdvd : j.factorial ^ p * p.factorial ∣ (j * p).factorial :=
      ⟨Nat.uniformBell p j, by rw [← hU]; ring⟩
    rw [← hdiv]
    have hU0 : Nat.uniformBell p j ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_mul] at hU
      exact (Nat.factorial_ne_zero _) hU.symm
    have hX : (j.factorial) ^ p ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
    have hv : padicValNat p ((j * p).factorial) = padicValNat p (Nat.uniformBell p j)
        + p * padicValNat p j.factorial + 1 := by
      rw [← hU, padicValNat.mul (mul_ne_zero hU0 hX) (Nat.factorial_ne_zero _),
        padicValNat.mul hU0 hX, padicValNat.pow _ _, hv1]
    have hw : padicValNat p ((j * p).factorial) = padicValNat p j.factorial + j := by
      rw [mul_comm j p, padicValNat_factorial_mul]
    have hj : padicValNat p j.factorial = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h
      have := (hp.dvd_factorial).mp h
      omega
    have hUj : padicValNat p (Nat.uniformBell p j) = j - 1 := by
      rw [hj] at hv hw
      omega
    refine ⟨hdvd, hUj, ?_⟩
    exact dvd_of_one_le_padicValNat (by omega)
