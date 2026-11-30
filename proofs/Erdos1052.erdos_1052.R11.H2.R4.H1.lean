import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace A8E1052R11H2R4a

lemma pow_mod5 (p e : ℕ) (hp : p % 5 ≠ 0) : p ^ e % 5 = (p % 5) ^ (e % 4) % 5 := by
  have h4 : p ^ 4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have : p % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases h : p % 5 <;> simp_all
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ e = 4 * q + r :=
    ⟨e / 4, e % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod e 4).symm⟩
  have her : (4 * q + r) % 4 = r := by omega
  rw [her, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 4), h4, one_pow, ← Nat.pow_mod]
  simp

lemma two_pow_mod5 (a : ℕ) : (a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1) := by
  have hm := pow_mod5 2 a (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]
  have : a % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : a % 4 <;> simp

end A8E1052R11H2R4a

open A8E1052R11H2R4a in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hn h5 hbal
  have hn0 : n ≠ 0 := hn.2.ne'
  have hv5 : 1 ≤ n.factorization 5 := (Nat.prime_five.dvd_iff_one_le_factorization hn0).1 h5
  refine ⟨hv5, two_pow_mod5 _, ?_⟩
  rw [hbal]
  set T := (n.primeFactors.erase 2).erase 5 with hT
  have hcard : (T.filter (fun p => p ^ n.factorization p % 5 = 4)).card ≤
      ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 5 := by
    rw [Finset.card_eq_sum_ones]
    calc ∑ p ∈ T.filter (fun p => p ^ n.factorization p % 5 = 4), 1
        ≤ ∑ p ∈ T.filter (fun p => p ^ n.factorization p % 5 = 4),
            (1 + p ^ n.factorization p).factorization 5 := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have h4 := (Finset.mem_filter.1 hp).2
          have hd : 5 ∣ 1 + p ^ n.factorization p := by omega
          exact (Nat.prime_five.dvd_iff_one_le_factorization (by positivity)).1 hd
      _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 5 :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hite : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with h
    · have hd : 5 ∣ 2 ^ padicValNat 2 n + 1 := (two_pow_mod5 _).1 h
      rw [add_comm] at hd
      exact (Nat.prime_five.dvd_iff_one_le_factorization (by positivity)).1 hd
    · exact Nat.zero_le _
  omega
