import OMAReductions.R_Erdos396_erdos_396_R27

namespace A8Erdos396R27

lemma cb_not_dvd {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (h : 2 * n < 3 * p) (hpn : p ≤ n) :
    (n.centralBinom).factorization p = 0 ∧ ¬ p ∣ n.centralBinom := by
  have h0 : (n.centralBinom).factorization p = 0 :=
    Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn h
  refine ⟨h0, fun hd => ?_⟩
  have := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne').1 hd
  omega

lemma desc_dvd_iff {k n p : ℕ} (hk : k < n) (hp : p.Prime) (h : 2 * n < 3 * p) :
    p ∣ n.descFactorial (k + 1) ↔ p ∈ Finset.Icc (n - k) n := by
  rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finset_prod_iff hp.prime]
  constructor
  · rintro ⟨i, hi, hdvd⟩
    rw [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ := hdvd
    rw [Finset.mem_Icc]
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · omega
      · omega
    · have : p * 2 ≤ p * j := Nat.mul_le_mul_left p hj2
      omega
  · intro hm
    rw [Finset.mem_Icc] at hm
    refine ⟨n - p, ?_, ?_⟩
    · rw [Finset.mem_range]
      omega
    · have : n - (n - p) = p := by omega
      rw [this]

end A8Erdos396R27

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R27.H1 := by
  refine ⟨fun n p hn hp h hpn => A8Erdos396R27.cb_not_dvd hn hp h hpn,
    fun k n p hk hp h => A8Erdos396R27.desc_dvd_iff hk hp h, ?_⟩
  intro k n hn hk h3k hdvd m hm hmp
  have hm' := Finset.mem_Icc.1 hm
  have h2 : 2 * n < 3 * m := by omega
  have hd : m ∣ n.descFactorial (k + 1) := (A8Erdos396R27.desc_dvd_iff hk hmp h2).2 hm
  exact (A8Erdos396R27.cb_not_dvd hn hmp h2 hm'.2).2 (hd.trans hdvd)
