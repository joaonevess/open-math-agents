import OMAReductions.R_Erdos396_erdos_396_R30

namespace A8Erdos396R30

lemma small_digits {n p : ℕ} (hp : 2 ≤ p) :
    ∀ i, (∀ j < i, 2 * ((n / p ^ j) % p) < p) → 2 * (n % p ^ i) < p ^ i := by
  intro i
  induction i with
  | zero => intro _; simp [Nat.mod_one]
  | succ i ih =>
    intro h
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h i (by omega)
    rw [Nat.mod_pow_succ]
    have h3 : p ^ i * (2 * ((n / p ^ i) % p)) ≤ p ^ i * (p - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : p ^ (i + 1) = p ^ i * (p - 1) + p ^ i := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      ring
    have h5 : 2 * (n % p ^ i + p ^ i * ((n / p ^ i) % p)) =
        2 * (n % p ^ i) + p ^ i * (2 * ((n / p ^ i) % p)) := by ring
    omega

lemma dvd_cb_iff {n p a : ℕ} (hp : p.Prime) (h : 2 * n < p ^ a) :
    p ∣ n.centralBinom ↔ ∃ i ∈ Finset.range a, p ≤ 2 * ((n / p ^ i) % p) := by
  have hp2 := hp.two_le
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.centralBinom_zero, Nat.zero_div, Nat.zero_mod, mul_zero]
    constructor
    · intro hd
      exact absurd (Nat.le_of_dvd one_pos hd) (by omega)
    · rintro ⟨i, _, hi⟩
      omega
  have hlog : Nat.log p (n + n) < a := Nat.log_lt_of_lt_pow (by omega) (by rw [← two_mul]; exact h)
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos n).ne',
    Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog,
    Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    by_contra hcon
    push Not at hcon
    have := small_digits (n := n) hp2 i (fun j hj => hcon j (Finset.mem_range.2 (by omega)))
    omega
  · rintro ⟨j, hj, hpj⟩
    have hdj : (n / p ^ j) % p ≤ n / p ^ j := Nat.mod_le _ _
    have hmul : p ^ j * (n / p ^ j) ≤ n := Nat.mul_div_le n (p ^ j)
    have hA : p ^ (j + 1) ≤ 2 * (p ^ j * ((n / p ^ j) % p)) :=
      calc p ^ (j + 1) = p ^ j * p := pow_succ p j
        _ ≤ p ^ j * (2 * ((n / p ^ j) % p)) := Nat.mul_le_mul_left _ hpj
        _ = 2 * (p ^ j * ((n / p ^ j) % p)) := by ring
    have hB : p ^ j * ((n / p ^ j) % p) ≤ p ^ j * (n / p ^ j) := Nat.mul_le_mul_left _ hdj
    have hle : p ^ (j + 1) ≤ 2 * n := by omega
    have hja : j + 1 < a := (Nat.pow_lt_pow_iff_right (by omega)).1 (lt_of_le_of_lt hle h)
    refine ⟨j + 1, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, hja⟩, ?_⟩⟩
    rw [Nat.mod_pow_succ]
    generalize n % p ^ j = r
    omega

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

end A8Erdos396R30

open A8Erdos396R30 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R30.H1 := by
  refine ⟨fun n p a hp h => ⟨?_, dvd_cb_iff hp h⟩, ?_⟩
  · have := Fact.mk hp
    have hl := Choose.choose_modEq_prod_range_choose_nat (n := 2 * n) (k := n) (p := p) (a := a) h
      (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact hl
  · intro k n hk
    have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    have hc0 := (Nat.centralBinom_pos n).ne'
    constructor
    · intro hd
      refine ⟨fun p _ _ => (Nat.factorization_le_iff_dvd hd0 hc0).2 hd p, ?_⟩
      intro p hp _ hpd
      exact (dvd_cb_iff hp (Nat.lt_pow_succ_log_self hp.one_lt (2 * n))).1 (hpd.trans hd)
    · rintro ⟨hlow, hhigh⟩
      rw [← Nat.factorization_le_iff_dvd hd0 hc0]
      intro p
      by_cases hp : p.Prime
      · by_cases hpM : p ≤ max k (Nat.sqrt n)
        · exact hlow p hp hpM
        · push Not at hpM
          by_cases hpd : p ∣ n.descFactorial (k + 1)
          · have hdig := hhigh p hp hpM hpd
            have hcb := (dvd_cb_iff hp (Nat.lt_pow_succ_log_self hp.one_lt (2 * n))).2 hdig
            have h1 := (hp.dvd_iff_one_le_factorization hc0).1 hcb
            have hpk : k < p := lt_of_le_of_lt (le_max_left _ _) hpM
            have hsq : Nat.sqrt n < p := lt_of_le_of_lt (le_max_right _ _) hpM
            have hn2 : n < p ^ 2 := by rw [sq]; exact Nat.sqrt_lt.1 hsq
            have h2 := desc_le_one hk hp hpk hn2
            omega
          · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
            exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        exact Nat.zero_le _
