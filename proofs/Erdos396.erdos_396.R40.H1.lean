import OMAReductions.R_Erdos396_erdos_396_R40

namespace A5E396R40

open Finset

lemma carry (a c m : ℕ) (hm : 0 < m) : m ≤ a % m + c % m ↔ (a + c) % m < a % m := by
  rw [Nat.add_mod]
  have ha := Nat.mod_lt a hm
  have hc := Nat.mod_lt c hm
  by_cases hs : m ≤ a % m + c % m
  · rw [Nat.mod_eq_sub_mod hs, Nat.mod_eq_of_lt (show a % m + c % m - m < m by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show a % m + c % m < m by omega)]
    omega

lemma K1 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) :
    (n.choose (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
        (fun j => n % p ^ j < (k + 1) % p ^ j)).card := by
  rw [Nat.factorization_choose hp (by omega : k + 1 ≤ n)
    (lt_of_le_of_lt (Nat.log_mono_right (by omega : n ≤ 2 * n)) (Nat.lt_succ_self _))]
  congr 1
  apply Finset.filter_congr
  intro j _
  have hm : 0 < p ^ j := pow_pos hp.pos j
  have := carry (k + 1) (n - (k + 1)) (p ^ j) hm
  rw [show k + 1 + (n - (k + 1)) = n by omega] at this
  exact this

lemma K2 (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) (Nat.lt_succ_self _)]
  congr 1
  apply Finset.filter_congr
  intro j _
  rw [show 2 * n - n = n by omega, two_mul]

lemma mod_of_dvd (n i m : ℕ) (hin : i ≤ n) (him : i < m) (hd : m ∣ n - i) : n % m = i := by
  obtain ⟨c, hc⟩ := hd
  have : n = i + m * c := by omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt him]

lemma K3 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp : k + 1 < p) :
    (n.descFactorial (k + 1)).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)).card := by
  have hlt : 2 * n < p ^ (Nat.log p (2 * n) + 1) := Nat.lt_pow_succ_log_self hp.one_lt _
  rw [Nat.descFactorial_eq_prod_range,
    Nat.factorization_prod (fun i hi => by rw [Finset.mem_range] at hi; omega),
    Finset.sum_apply']
  have step : ∀ i ∈ Finset.range (k + 1), (n - i).factorization p =
      ∑ j ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), if p ^ j ∣ n - i then 1 else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.factorization_eq_card_pow_dvd_of_lt (b := Nat.log p (2 * n) + 1) hp
      (show 0 < n - i by omega) (show n - i < p ^ (Nat.log p (2 * n) + 1) by omega),
      Finset.card_filter]
  rw [Finset.sum_congr rfl step, Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_Ico] at hj
  have hpj : k + 1 < p ^ j := lt_of_lt_of_le hkp
    (calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1)
  rw [← Finset.card_filter]
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨n % p ^ j, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hd⟩
      exact (mod_of_dvd n i (p ^ j) (by omega) (by omega) hd).symm
    · rintro rfl
      exact ⟨h, Nat.dvd_sub_mod n⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hd
    rw [Finset.mem_range] at hi
    have := mod_of_dvd n i (p ^ j) (by omega) (by omega) hd
    omega

lemma part_b (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (hkp2 : 2 * (k + 1) ≤ p) :
    (n.descFactorial (k + 1)).factorization p + (n.centralBinom).factorization p ≤
      Nat.log p (2 * n) ∧
    ((n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p →
      p ^ (2 * (n.descFactorial (k + 1)).factorization p) ≤ 2 * n) := by
  rw [K3 k n p hkn hp (by omega), K2 n p hp]
  have hdisj : Disjoint
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1))
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) := by
    rw [Finset.disjoint_filter]
    intro j hj h1 h2
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have : p ≤ p ^ j :=
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
    omega
  have hcard : ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)).card +
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      Nat.log p (2 * n) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc _ ≤ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
            (Finset.filter_subset _ _))
      _ = Nat.log p (2 * n) := by simp
  refine ⟨hcard, fun hle => ?_⟩
  calc p ^ (2 * ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
          (fun j => n % p ^ j < k + 1)).card) ≤ p ^ Nat.log p (2 * n) :=
        Nat.pow_le_pow_right hp.pos (by omega)
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

lemma part_c (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      ((∀ p : ℕ, p.Prime → p < 2 * (k + 1) →
          (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p) ∧
        ∀ p : ℕ, p.Prime → 2 * (k + 1) ≤ p →
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => n % p ^ j < k + 1)).card ≤
            ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
              (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)) := by
  have hd0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hd0 hc0, Finsupp.le_def]
  constructor
  · intro h
    refine ⟨fun p _ _ => h p, fun p hp hkp2 => ?_⟩
    have := h p
    rwa [K3 k n p hkn hp (by omega), K2 n p hp] at this
  · rintro ⟨h1, h2⟩ p
    by_cases hp : p.Prime
    · by_cases hpk : p < 2 * (k + 1)
      · exact h1 p hp hpk
      · rw [K3 k n p hkn hp (by omega), K2 n p hp]
        exact h2 p hp (by omega)
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end A5E396R40

open A5E396R40 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R40.H1 :=
  ⟨fun k n p hkn hp => K1 k n p hkn hp, fun k n p hkn hp hkp2 => part_b k n p hkn hp hkp2,
    fun k n hkn => part_c k n hkn⟩
