import OMAReductions.R_Erdos396_erdos_396_R43

namespace A9E396R43

lemma low (p n L : ℕ) (hp : p.Prime) (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    ∀ j, j ≤ L → 2 * (n % p ^ j) < p ^ j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [pow_zero, Nat.mod_one]
    omega
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [Nat.mod_pow_succ, pow_succ]
    have hpj : 0 < p ^ j := pow_pos hp.pos j
    generalize n % p ^ j = a at h1 ⊢
    generalize (n / p ^ j) % p = d at h2 ⊢
    generalize p ^ j = q at h1 hpj ⊢
    nlinarith [Nat.mul_le_mul_left q (show 2 * d + 1 ≤ p by omega)]

lemma fact_le (p n L : ℕ) (hp : p.Prime) (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := Nat.log p (n + n) + 1) (by omega)]
  have hsub : ({i ∈ Finset.Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} :
      Finset ℕ) ⊆ Finset.Ico (L + 1) (Nat.log p (n + n) + 1) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨?_, hi.1.2⟩
    by_contra hc
    have := low p n L hp h i (by omega)
    omega
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

lemma part1 (p n L : ℕ) (hp : p.Prime) (h : ∀ m : ℕ, m < L → 2 * ((n / p ^ m) % p) < p) :
    (∀ j ∈ Finset.Ico 1 (L + 1), 2 * (n % p ^ j) < p ^ j) ∧
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) - L ∧
    (2 * n < p ^ L → ¬ p ∣ n.centralBinom) := by
  refine ⟨fun j hj => by
      simp only [Finset.mem_Ico] at hj
      exact low p n L hp h j (by omega),
    fact_le p n L hp h, ?_⟩
  intro hlt hd
  have hf := fact_le p n L hp h
  have h1 : 1 ≤ (n.centralBinom).factorization p :=
    (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hd
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have := hp.one_lt
    simp at hd
    omega
  · have hlog : Nat.log p (2 * n) < L := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

end A9E396R43

open A9E396R43 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R43.H1 := by
  refine ⟨fun p n L hp h => part1 p n L hp h, ?_⟩
  intro k n hkn
  constructor
  · intro hd
    refine ⟨?_, hd⟩
    intro p L hp hpd h
    have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hv := Nat.factorization_le_factorization_of_dvd_right (a := p) hd hd0
      (Nat.centralBinom_ne_zero n)
    have hf := fact_le p n L hp h
    have h1 : 1 ≤ (n.descFactorial (k + 1)).factorization p :=
      (hp.dvd_iff_one_le_factorization hd0).mp hpd
    have hle : L + (n.descFactorial (k + 1)).factorization p ≤ Nat.log p (2 * n) := by omega
    calc p ^ (L + (n.descFactorial (k + 1)).factorization p)
        ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos hle
      _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)
  · exact fun h => h.2
