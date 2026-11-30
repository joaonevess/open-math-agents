import OMAReductions.R_Erdos396_erdos_396_R19

namespace A7Erdos396

lemma tele (m n : ℕ) (h : m ≤ n) :
    n.descFactorial m * n.centralBinom =
      2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (n - m).centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ih' := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 := ⟨n - m - 1, by omega⟩
    have hj2 : n - (m + 1) = j := by omega
    have hstep := Nat.succ_mul_centralBinom_succ j
    have hodd : 2 * (n - m) - 1 = 2 * j + 1 := by omega
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, hj2, hodd, mul_assoc, ih', hj]
    calc (j + 1) * (2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (j + 1).centralBinom)
        = 2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * ((j + 1) * (j + 1).centralBinom) := by
          ring
      _ = 2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (2 * (2 * j + 1) * j.centralBinom) := by
          rw [hstep]
      _ = 2 ^ (m + 1) * ((∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (2 * j + 1)) *
            j.centralBinom := by ring

lemma cop (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hpk : 2 * k + 2 < p)
    (hd : p ∣ n.descFactorial (k + 1)) :
    Nat.Coprime p (2 ^ (k + 1) * ∏ i ∈ Finset.range (k + 1), (2 * (n - i) - 1)) := by
  rw [Nat.descFactorial_eq_prod_range] at hd
  obtain ⟨j, hj, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
  have hj' := Finset.mem_range.mp hj
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right
    rw [Nat.coprime_primes hp Nat.prime_two]
    omega
  · apply Nat.Coprime.prod_right
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hp.coprime_iff_not_dvd]
    intro hpi
    have h2j : p ∣ 2 * (n - j) := dvd_mul_of_dvd_right hpj 2
    by_cases hij : i < j
    · have hsub : p ∣ (2 * (n - i) - 1) - 2 * (n - j) := Nat.dvd_sub hpi h2j
      have heq : (2 * (n - i) - 1) - 2 * (n - j) = 2 * (j - i) - 1 := by omega
      rw [heq] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega
    · have hsub : p ∣ 2 * (n - j) - (2 * (n - i) - 1) := Nat.dvd_sub h2j hpi
      have heq : 2 * (n - j) - (2 * (n - i) - 1) = 2 * (i - j) + 1 := by omega
      rw [heq] at hsub
      have := Nat.le_of_dvd (by omega) hsub
      omega

end A7Erdos396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R19.H1 :=
  ⟨A7Erdos396.tele, A7Erdos396.cop⟩
