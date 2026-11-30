import OMAReductions.R_Erdos396_erdos_396_R26

open Nat

namespace A8Erdos396R26

lemma v_fact (p m : ℕ) (hp : p.Prime) :
    (p - 1) * (m !).factorization p + (p.digits m).sum = m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := Nat.digit_sum_le p m
  omega

lemma v_cb (p n : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum = 2 * (p.digits n).sum := by
  have h1 := v_fact p (2 * n) hp
  have h2 := v_fact p n hp
  have hmul : (2 * n)! = n.centralBinom * (n ! * n !) := by
    rw [Nat.centralBinom_eq_two_mul_choose, ← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)]
    have : 2 * n - n = n := by omega
    rw [this]
    ring
  have hf : ((2 * n)!).factorization p =
      (n.centralBinom).factorization p + 2 * (n !).factorization p := by
    rw [hmul, Nat.factorization_mul (Nat.centralBinom_pos n).ne' (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.add_apply]
    ring
  rw [hf, mul_add] at h1
  have h3 : (p - 1) * (2 * (n !).factorization p) = 2 * ((p - 1) * (n !).factorization p) := by ring
  rw [h3] at h1
  omega

lemma v_desc (p n k : ℕ) (hp : p.Prime) (hk : k < n) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum := by
  have h1 := v_fact p n hp
  have h2 := v_fact p (n - (k + 1)) hp
  have hmul := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hf : (n !).factorization p =
      ((n - (k + 1))!).factorization p + (n.descFactorial (k + 1)).factorization p := by
    rw [← hmul, Nat.factorization_mul (by positivity) hd0]
    simp only [Finsupp.add_apply]
  rw [hf, mul_add] at h1
  omega

end A8Erdos396R26

open A8Erdos396R26 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R26.H1 := by
  intro k n hk
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hc0 := (Nat.centralBinom_pos n).ne'
  refine ⟨fun p hp => ⟨?_, ?_, v_cb p n hp, v_desc p n k hp hk⟩, ?_⟩
  · have hlog : Nat.log p (n + n) < Nat.log p (2 * n) + 1 := by rw [two_mul]; omega
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
    simp only [two_mul]
  · have hb1 : Nat.log p n < Nat.log p (2 * n) + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    have hb2 : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    have hmul := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
    have hf : (n !).factorization p =
        ((n - (k + 1))!).factorization p + (n.descFactorial (k + 1)).factorization p := by
      rw [← hmul, Nat.factorization_mul (by positivity) hd0]
      simp only [Finsupp.add_apply]
    rw [Nat.factorization_factorial hp hb1, Nat.factorization_factorial hp hb2] at hf
    have hle : ∀ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ i ≤ n / p ^ i :=
      fun i _ => Nat.div_le_div_right (by omega)
    have hsum : ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) +
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n - (k + 1)) / p ^ i =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), n / p ^ i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hle i hi))
    omega
  · rw [← Nat.factorization_le_iff_dvd hd0 hc0]
    constructor
    · intro h p hp
      have h1 := v_cb p n hp
      have h2 := v_desc p n k hp hk
      have h3 := Nat.mul_le_mul_left (p - 1) (h p)
      omega
    · intro h p
      by_cases hp : p.Prime
      · have h1 := v_cb p n hp
        have h2 := v_desc p n k hp hk
        have h3 := h p hp
        have hp1 : 0 < p - 1 := by have := hp.two_le; omega
        have h4 : (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
            (p - 1) * (n.centralBinom).factorization p := by omega
        exact Nat.le_of_mul_le_mul_left h4 hp1
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
