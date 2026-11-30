import OMAReductions.R_Erdos396_erdos_396_R37

namespace A8Erdos396R37

lemma fac_cb {n p : ℕ} (hp : p.Prime) (h : 2 * n < p ^ 2) :
    (n.centralBinom).factorization p = (2 * n) / p - 2 * (n / p) := by
  have hp0 := hp.pos
  have e1 : 2 * n / p = 2 * (n / p) + 2 * (n % p) / p := by
    have hdm := Nat.div_add_mod n p
    have : 2 * n = 2 * (n % p) + p * (2 * (n / p)) := by
      nth_rewrite 1 [← hdm]
      ring
    rw [this, Nat.add_mul_div_left _ _ hp0]
    ring
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  have hlog : Nat.log p (n + n) < 2 := Nat.log_lt_of_lt_pow (by omega) (by rw [← two_mul]; exact h)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog, ← two_mul,
    e1]
  have hI : Finset.Ico 1 2 = {1} := rfl
  rw [hI, Finset.filter_singleton, pow_one]
  have hlt : n % p < p := Nat.mod_lt _ hp0
  split_ifs with hc
  · have : 2 * (n % p) / p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [this]
  · have : 2 * (n % p) / p = 0 := Nat.div_eq_of_lt (by omega)
    simp [this]

lemma desc_le_one {k n p : ℕ} (hk : k < n) (hp : p.Prime) (hpk : k < p) (hn : n < p ^ 2) :
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hmul := Nat.factorial_mul_descFactorial (show k + 1 ≤ n by omega)
  have hf : (n.factorial).factorization p =
      ((n - (k + 1)).factorial).factorization p + (n.descFactorial (k + 1)).factorization p := by
    rw [← hmul, Nat.factorization_mul (Nat.factorial_ne_zero _) hd0]
    simp only [Finsupp.add_apply]
  have hl1 : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega) hn
  have hl2 : Nat.log p (n - (k + 1)) < 2 :=
    lt_of_le_of_lt (Nat.log_mono_right (by omega)) hl1
  rw [Nat.factorization_factorial hp hl1, Nat.factorization_factorial hp hl2] at hf
  have hI : Finset.Ico 1 2 = {1} := rfl
  rw [hI, Finset.sum_singleton, Finset.sum_singleton, pow_one] at hf
  have hp0 := hp.pos
  have key : n / p ≤ (n - (k + 1)) / p + 1 := by
    rcases Nat.lt_or_ge n p with hlt | hge
    · rw [Nat.div_eq_of_lt hlt]; exact Nat.zero_le _
    · have h1 : (n - p) / p ≤ (n - (k + 1)) / p := Nat.div_le_div_right (by omega)
      have h2 : (n - p) / p + 1 = n / p := by
        rw [← Nat.add_div_right _ hp0, Nat.sub_add_cancel hge]
      omega
  omega

lemma band {m k n p : ℕ} (hk : k < n) (hp : p.Prime) (hpm : 2 * (m + 1) ≤ p)
    (hpk : k < p) (h1 : m * p ≤ n) (h2 : n < (m + 1) * p) :
    (n.centralBinom).factorization p = (if (2 * m + 1) * p ≤ 2 * n then 1 else 0) ∧
    (n.descFactorial (k + 1)).factorization p ≤ 1 := by
  have e1 : (m + 1) * p = m * p + p := by ring
  have e2 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
  have e3 : (2 * m + 1 + 1) * p = 2 * (m * p) + 2 * p := by ring
  have e4 : 2 * m * p = 2 * (m * p) := by ring
  have e5 : (2 * (m + 1)) * p = 2 * (m * p) + 2 * p := by ring
  have hpp : (2 * (m + 1)) * p ≤ p * p := Nat.mul_le_mul_right p hpm
  have hpp2 : (m + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have h2n : 2 * n < p ^ 2 := by rw [sq]; omega
  have hnp : n < p ^ 2 := by rw [sq]; omega
  refine ⟨?_, desc_le_one hk hp hpk hnp⟩
  rw [fac_cb hp h2n]
  have hq : n / p = m := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hq]
  split_ifs with hc
  · have : 2 * n / p = 2 * m + 1 := Nat.div_eq_of_lt_le hc (by omega)
    omega
  · have : 2 * n / p = 2 * m := Nat.div_eq_of_lt_le (by omega) (by omega)
    omega

end A8Erdos396R37

open A8Erdos396R37 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R37.H1 := by
  refine ⟨fun m k n p _ hk hp hpm hpk h1 h2 => band hk hp hpm hpk h1 h2, ?_⟩
  intro M k n hM hk
  dsimp only
  generalize hB : max (max k (2 * (M + 1))) (n / (M + 1)) = B
  have hkB : k ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hMB : 2 * (M + 1) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hnB : n / (M + 1) ≤ B := hB ▸ le_max_right _ _
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hc0 := (Nat.centralBinom_pos n).ne'
  constructor
  · intro hdvd
    refine ⟨?_, fun p _ _ => (Nat.factorization_le_iff_dvd hd0 hc0).2 hdvd p⟩
    intro m _ hmM p hp hBp h1 h2 hpd
    have hcb := hpd.trans hdvd
    have e1 : (m + 1) * p = m * p + p := by ring
    have e2 : (2 * m + 1) * p = 2 * (m * p) + p := by ring
    have hb := (band hk hp (by omega) (by omega) h1 (by omega)).1
    rw [if_neg (by omega)] at hb
    have := (hp.dvd_iff_one_le_factorization hc0).1 hcb
    omega
  · rintro ⟨hforb, hlow⟩
    rw [← Nat.factorization_le_iff_dvd hd0 hc0]
    intro p
    by_cases hp : p.Prime
    · by_cases hpB : p ≤ B
      · exact hlow p hp hpB
      · push Not at hpB
        by_cases hpd : p ∣ n.descFactorial (k + 1)
        · have hp0 := hp.pos
          have hpn : p ≤ n := by
            have hpd' := hpd
            rw [Nat.descFactorial_eq_prod_range, Prime.dvd_finset_prod_iff hp.prime] at hpd'
            obtain ⟨i, hi, hdi⟩ := hpd'
            rw [Finset.mem_range] at hi
            have := Nat.le_of_dvd (by omega) hdi
            omega
          have hnM : n < (M + 1) * p := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < M + 1)).1 (lt_of_le_of_lt hnB hpB)
            rw [mul_comm]
            exact this
          have hm1 : 1 ≤ n / p := Nat.div_pos hpn hp0
          have hmM : n / p ≤ M := by
            have := (Nat.div_lt_iff_lt_mul hp0).2 hnM
            omega
          have hdm := Nat.div_add_mod n p
          have hmod := Nat.mod_lt n hp0
          have e0 : n / p * p = p * (n / p) := mul_comm _ _
          have e1 : (n / p + 1) * p = p * (n / p) + p := by ring
          have e2 : (2 * (n / p) + 1) * p = 2 * (p * (n / p)) + p := by ring
          have h1 : n / p * p ≤ n := by omega
          have h2 : n < (n / p + 1) * p := by omega
          obtain ⟨hcb, hdl⟩ := band hk hp (by omega) (by omega) h1 h2
          by_cases hc : (2 * (n / p) + 1) * p ≤ 2 * n
          · rw [hcb, if_pos hc]
            exact hdl
          · exact absurd hpd (hforb (n / p) hm1 hmM p hp hpB h1 (by omega))
        · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
          exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
