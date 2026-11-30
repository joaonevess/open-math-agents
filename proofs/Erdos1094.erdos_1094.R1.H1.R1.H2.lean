import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H2 := by
  intro n k hk h2k hmin
  obtain ⟨q, hq⟩ : ∃ q, q = n / k := ⟨_, rfl⟩
  have hr : n % k < k := Nat.mod_lt n hk
  have hnq : n = k * q + n % k := by rw [hq]; exact (Nat.div_add_mod n k).symm
  have hq2 : 2 ≤ q := by rw [hq]; exact (Nat.le_div_iff_mul_le hk).mpr (by linarith)
  have hm0 : 0 < k * q := by positivity
  have hdesc : k * q ∣ n.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    have : k * q = n - n % k := by omega
    rw [this]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hr)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hdesc
  have hsmall : ∀ p, p.Prime → p ∣ k * q → p ≤ k := by
    intro p hp hpm
    by_contra hpk
    push_neg at hpk
    have hpC : p ∣ n.choose k := by
      have h1 : p ∣ k.factorial * n.choose k := dvd_trans hpm hdesc
      rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
      · exact absurd (hp.dvd_factorial.mp h) (by omega)
      · exact h
    have hge : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpC
    have hgt : n / k < p := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hmin hge)
    rw [← hq] at hgt
    have hcop : Nat.Coprime p k :=
      (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => absurd (Nat.le_of_dvd hk h) (by omega))
    have hpk' : p * k ∣ k * q := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hpm (dvd_mul_right k q)
    have hle : p * k ≤ k * q := Nat.le_of_dvd hm0 hpk'
    have h3 : (q + 1) * k ≤ p * k := Nat.mul_le_mul_right k hgt
    nlinarith
  have hcop : Nat.Coprime (k * q) (n.choose k) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpC
    have h1 := hsmall p hp hpm
    have hge : (n.choose k).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hpC
    have := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hmin hge)
    omega
  have hfac : k * q ∣ k.factorial := Nat.Coprime.dvd_of_dvd_mul_right hcop hdesc
  have hle : k * q ≤ k.factorial := Nat.le_of_dvd (Nat.factorial_pos k) hfac
  omega
