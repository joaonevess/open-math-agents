import OMAReductions.R_Erdos396_erdos_396_R38

namespace A8E396R38

lemma cb_sum (p m b : ℕ) (hp : p.Prime) (hb : Nat.log p (m + m) < b) :
    (m.centralBinom).factorization p =
      ∑ i ∈ Finset.Ico 1 b, if p ^ i ≤ m % p ^ i + m % p ^ i then 1 else 0 := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb,
    Finset.card_filter]

lemma mod_low (p r q t i : ℕ) (hi : i ≤ r) : (p ^ r * q + t) % p ^ i = t % p ^ i := by
  have h : p ^ r * q = p ^ i * (p ^ (r - i) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi]
  rw [h, add_comm, Nat.add_mul_mod_self_left]

lemma mod_high (p r q t j : ℕ) (hp : 0 < p) (ht : t < p ^ r) :
    (p ^ r * q + t) % p ^ (j + r) = p ^ r * (q % p ^ j) + t := by
  have hq := Nat.div_add_mod q (p ^ j)
  have hpj : 0 < p ^ j := pow_pos hp j
  have hlt : q % p ^ j < p ^ j := Nat.mod_lt _ hpj
  have e : p ^ r * q + t = (p ^ r * (q % p ^ j) + t) + p ^ (j + r) * (q / p ^ j) := by
    conv_lhs => rw [← hq]
    rw [pow_add]
    ring
  rw [e, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have h1 : p ^ r * (q % p ^ j + 1) ≤ p ^ r * p ^ j := Nat.mul_le_mul_left _ hlt
  rw [mul_add, mul_one] at h1
  rw [pow_add]
  nlinarith

lemma cond_high (p r X t j : ℕ) (ht : 2 * t < p ^ r) :
    (p ^ (j + r) ≤ (p ^ r * X + t) + (p ^ r * X + t)) ↔ (p ^ j ≤ X + X) := by
  rw [pow_add]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have h2 : p ^ r * (X + X + 1) ≤ p ^ r * p ^ j := Nat.mul_le_mul_left _ hc
    nlinarith
  · intro h
    have h2 : p ^ r * p ^ j ≤ p ^ r * (X + X) := Nat.mul_le_mul_left _ h
    nlinarith

lemma t_high (p r t j : ℕ) (hp : 0 < p) (ht : 2 * t < p ^ r) :
    ¬ (p ^ (j + r) ≤ t % p ^ (j + r) + t % p ^ (j + r)) := by
  have hle : p ^ r ≤ p ^ (j + r) := Nat.pow_le_pow_right hp (by omega)
  rw [Nat.mod_eq_of_lt (show t < p ^ (j + r) by omega)]
  omega

lemma log_lt (p x B : ℕ) (hp : 1 < p) (hx : x ≤ B) : Nat.log p x < B + 1 :=
  Nat.log_lt_of_lt_pow' (by omega)
    (lt_of_lt_of_le (Nat.lt_pow_self hp) (Nat.pow_le_pow_right (by omega) (by omega)))

lemma sum_split (r B : ℕ) (hB : 1 ≤ B) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Ico 1 (r + B), f i =
      ∑ i ∈ Finset.Ico 1 (r + 1), f i + ∑ j ∈ Finset.Ico 1 B, f (j + r) := by
  rw [Finset.sum_Ico_add' f 1 B r, show 1 + r = r + 1 by omega, show B + r = r + B by omega,
    Finset.sum_Ico_consecutive f (show 1 ≤ r + 1 by omega) (show r + 1 ≤ r + B by omega)]

lemma partA (p r q t : ℕ) (hp : p.Prime) (ht : 2 * t < p ^ r) :
    ((p ^ r * q + t).centralBinom).factorization p =
      (q.centralBinom).factorization p + (t.centralBinom).factorization p := by
  have hp0 := hp.pos
  have hp1 := hp.one_lt
  have hlogm : Nat.log p ((p ^ r * q + t) + (p ^ r * q + t)) <
      r + ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1) := by
    have := log_lt p ((p ^ r * q + t) + (p ^ r * q + t))
      ((p ^ r * q + t) + (p ^ r * q + t) + q + q) hp1 (by omega)
    omega
  have hlogt : Nat.log p (t + t) <
      r + ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1) := by
    have := log_lt p (t + t) ((p ^ r * q + t) + (p ^ r * q + t) + q + q) hp1 (by omega)
    omega
  have hlogq : Nat.log p (q + q) < ((p ^ r * q + t) + (p ^ r * q + t) + q + q) + 1 :=
    log_lt p (q + q) ((p ^ r * q + t) + (p ^ r * q + t) + q + q) hp1 (by omega)
  rw [cb_sum p _ _ hp hlogm, cb_sum p _ _ hp hlogt, cb_sum p _ _ hp hlogq,
    sum_split r ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1) (by omega),
    sum_split r ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1) (by omega)]
  have e1 : ∑ i ∈ Finset.Ico 1 (r + 1),
      (if p ^ i ≤ (p ^ r * q + t) % p ^ i + (p ^ r * q + t) % p ^ i then 1 else 0) =
      ∑ i ∈ Finset.Ico 1 (r + 1), (if p ^ i ≤ t % p ^ i + t % p ^ i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [mod_low p r q t i (by omega)]
  have e2 : ∑ j ∈ Finset.Ico 1 ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1),
      (if p ^ (j + r) ≤ (p ^ r * q + t) % p ^ (j + r) + (p ^ r * q + t) % p ^ (j + r)
        then 1 else 0) =
      ∑ j ∈ Finset.Ico 1 ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1),
      (if p ^ j ≤ q % p ^ j + q % p ^ j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [mod_high p r q t j hp0 (by omega)]
    simp only [cond_high p r (q % p ^ j) t j ht]
  have e3 : ∑ j ∈ Finset.Ico 1 ((p ^ r * q + t) + (p ^ r * q + t) + q + q + 1),
      (if p ^ (j + r) ≤ t % p ^ (j + r) + t % p ^ (j + r) then 1 else 0) = 0 :=
    Finset.sum_eq_zero (fun j _ => if_neg (t_high p r t j hp0 ht))
  omega

end A8E396R38

open A8E396R38

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  refine ⟨fun p r q t hp ht => partA p r q t hp ht, fun p r q hp => ?_, fun k n hkn h => ?_⟩
  · have := partA p r q 0 hp (by simpa using pow_pos hp.pos r)
    simpa using this
  · have hd0 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    have hc0 : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
    rw [← Nat.factorization_le_iff_dvd hd0 hc0, Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · rcases h p hp hpd with ⟨r, hr, hle⟩ | hle
        · refine hle.trans ?_
          have hspl := partA p r (n / p ^ r) (n % p ^ r) hp hr
          rw [Nat.div_add_mod] at hspl
          rw [hspl]
          omega
        · exact hle
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
