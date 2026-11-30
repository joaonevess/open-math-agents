import OMAReductions.R_oeis_a087201_R2

namespace A8A087201

lemma prod_ge (k : ℕ) : 6 ≤ ∏ i ∈ Finset.range (k + 2), Nat.nth Nat.Prime i := by
  induction k with
  | zero =>
    simp [Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.prod_range_succ]
    have := (Nat.prime_nth_prime (k + 2)).one_lt
    nlinarith

lemma prim_ge (n : ℕ) (hn : 3 ≤ n) :
    6 * Nat.nth Nat.Prime (n - 1) ≤ OMA.S_oeis_a087201.primorial n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  unfold OMA.S_oeis_a087201.primorial
  rw [show k + 3 - 1 = k + 2 by omega, show k + 3 = (k + 2) + 1 by omega,
    Finset.prod_range_succ]
  exact Nat.mul_le_mul_right _ (prod_ge k)

theorem h2 : ∀ n : ℕ, 3 ≤ n → 1 < OMA.S_oeis_a087201.a n ∧
    OMA.S_oeis_a087201.firstM n < OMA.S_oeis_a087201.a n ∧
    OMA.S_oeis_a087201.a n < OMA.S_oeis_a087201.primorial n ∧
    (OMA.S_oeis_a087201.primorial n - OMA.S_oeis_a087201.a n).Prime ∧
    Nat.nth Nat.Prime (n - 1) <
      OMA.S_oeis_a087201.primorial n - OMA.S_oeis_a087201.a n := by
  intro n hn
  have hP := prim_ge n hn
  have hp2 := (Nat.prime_nth_prime (n - 1)).two_le
  set P := OMA.S_oeis_a087201.primorial n with hPdef
  set p := Nat.nth Nat.Prime (n - 1) with hpdef
  obtain ⟨r1, hr1, hr1a, hr1b⟩ := Nat.exists_prime_lt_and_le_two_mul ((P - 2) / 2) (by omega)
  obtain ⟨r2, hr2, hr2a, hr2b⟩ :=
    Nat.exists_prime_lt_and_le_two_mul ((P - 2) / 2 / 2) (by omega)
  have hm1 : P - r1 ∈ {m : ℕ | 1 < m ∧ m < P ∧ (P - m).Prime} := by
    refine ⟨by omega, by omega, ?_⟩
    rwa [show P - (P - r1) = r1 by omega]
  have hF : OMA.S_oeis_a087201.firstM n ∈ {m : ℕ | 1 < m ∧ m < P ∧ (P - m).Prime} :=
    Nat.sInf_mem ⟨_, hm1⟩
  have hFle : OMA.S_oeis_a087201.firstM n ≤ P - r1 := Nat.sInf_le hm1
  have hm2 : P - r2 ∈ {m : ℕ | OMA.S_oeis_a087201.firstM n < m ∧ m < P ∧ (P - m).Prime} := by
    refine ⟨by omega, by omega, ?_⟩
    rwa [show P - (P - r2) = r2 by omega]
  have hA : OMA.S_oeis_a087201.a n ∈
      {m : ℕ | OMA.S_oeis_a087201.firstM n < m ∧ m < P ∧ (P - m).Prime} :=
    Nat.sInf_mem ⟨_, hm2⟩
  have hAle : OMA.S_oeis_a087201.a n ≤ P - r2 := Nat.sInf_le hm2
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hF1, _, _⟩ := hF
  refine ⟨by omega, hA1, hA2, hA3, by omega⟩

end A8A087201

theorem OMA.solution : OMA.R_oeis_a087201_R2.H2 := A8A087201.h2
