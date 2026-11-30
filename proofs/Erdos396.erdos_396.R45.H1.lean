import OMAReductions.R_Erdos396_erdos_396_R45
import Mathlib

open Finset Nat

namespace A7E396R45

lemma step2 (n q : ℕ) (hq : 0 < q) :
    (2 * n) / q - 2 * (n / q) = if q ≤ 2 * (n % q) then 1 else 0 := by
  have hd := Nat.div_add_mod n q
  have hm := Nat.mod_lt n hq
  have e : 2 * n / q = 2 * (n % q) / q + 2 * (n / q) := by
    have h2 : 2 * n = 2 * (n % q) + q * (2 * (n / q)) := by linarith
    rw [h2, Nat.add_mul_div_left _ _ hq]
  rw [e]
  split_ifs with h
  · have : 2 * (n % q) / q = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have : 2 * (n % q) / q = 0 := Nat.div_eq_of_lt (by omega)
    omega

lemma step_le (n m q : ℕ) (hq : 0 < q) (h : n < m + q) : n / q - m / q ≤ 1 := by
  have h1 : n / q ≤ (m + q) / q := Nat.div_le_div_right h.le
  rw [Nat.add_div_right m hq] at h1
  omega

lemma two_div_ge (n q : ℕ) : 2 * (n / q) ≤ 2 * n / q := by
  rcases Nat.eq_zero_or_pos q with h0 | hq
  · subst h0; simp
  · exact (Nat.le_div_iff_mul_le hq).2 (by nlinarith [Nat.div_mul_le_self n q])

lemma fac_cb (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  have key : (2 * n)! = n.centralBinom * n ! * n ! := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    exact this.symm
  have hv : padicValNat p ((2 * n)!) =
      padicValNat p n.centralBinom + padicValNat p (n !) + padicValNat p (n !) := by
    rw [key, padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero n),
      padicValNat.mul (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero n)]
  have hl : Nat.log p n < Nat.log p (2 * n) + 1 := by
    have := Nat.log_mono_right (b := p) (show n ≤ 2 * n by omega)
    omega
  rw [padicValNat_factorial (b := Nat.log p (2 * n) + 1) (by omega),
    padicValNat_factorial (b := Nat.log p (2 * n) + 1) hl] at hv
  have hsum : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), ((2 * n) / p ^ i - 2 * (n / p ^ i)) +
      (∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ i +
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ i) =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (2 * n) / p ^ i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have := two_div_ge n (p ^ i)
    omega
  omega

lemma desc_ne (n k : ℕ) (hk : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

lemma fac_desc (p n k : ℕ) (hp : p.Prime) (hk : k < n) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ j - (n - (k + 1)) / p ^ j) := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp]
  have key := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have hv : padicValNat p (n !) =
      padicValNat p ((n - (k + 1))!) + padicValNat p (n.descFactorial (k + 1)) := by
    rw [← key, padicValNat.mul (Nat.factorial_ne_zero _) (desc_ne n k hk)]
  have hl1 : Nat.log p n < Nat.log p (2 * n) + 1 := by
    have := Nat.log_mono_right (b := p) (show n ≤ 2 * n by omega)
    omega
  have hl2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 := by
    have := Nat.log_mono_right (b := p) (show n - (k + 1) ≤ 2 * n by omega)
    omega
  rw [padicValNat_factorial (b := Nat.log p (2 * n) + 1) hl1,
    padicValNat_factorial (b := Nat.log p (2 * n) + 1) hl2] at hv
  have hsum : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) +
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ i =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have : (n - (k + 1)) / p ^ i ≤ n / p ^ i := Nat.div_le_div_right (by omega)
    omega
  omega

end A7E396R45

open A7E396R45 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R45.H1 := by
  refine ⟨fun p k n hp hk => ⟨fun j _ => ⟨step2 n (p ^ j) (pow_pos hp.pos j), fun h =>
    step_le n (n - (k + 1)) (p ^ j) (pow_pos hp.pos j) (by omega)⟩,
    fac_cb p n hp, fac_desc p n k hp hk⟩, ?_⟩
  intro k n hk
  rw [← Nat.factorization_prime_le_iff_dvd (desc_ne n k hk) (Nat.centralBinom_ne_zero n)]
  constructor
  · intro h p hp _
    rw [← fac_desc p n k hp hk, ← fac_cb p n hp]
    exact h p hp
  · intro h p hp
    by_cases hpd : p ∣ n.descFactorial (k + 1)
    · rw [fac_desc p n k hp hk, fac_cb p n hp]
      exact h p hp hpd
    · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
      exact Nat.zero_le _
