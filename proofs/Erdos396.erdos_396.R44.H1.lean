import OMAReductions.R_Erdos396_erdos_396_R44

namespace A8E396R44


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


lemma part1 (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((n / p ^ n.factorization p).centralBinom).factorization p := by
  have h := Nat.ordProj_dvd n p
  have e := partA p (n.factorization p) (n / p ^ n.factorization p) 0 hp
    (by simpa using pow_pos hp.pos (n.factorization p))
  rw [add_zero, Nat.mul_div_cancel' h] at e
  simpa using e

lemma val_sub (p n i : ℕ) (hp : p.Prime) (hi0 : 0 < i) (hi : i < p ^ n.factorization p)
    (hin : i < n) : (n - i).factorization p = i.factorization p := by
  have hn : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hwi : p ^ i.factorization p ∣ i := Nat.ordProj_dvd i p
  have hwv : i.factorization p < n.factorization p := by
    have : p ^ i.factorization p ≤ i := Nat.le_of_dvd hi0 hwi
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt this hi)
  have hwn : p ^ i.factorization p ∣ n := (Nat.pow_dvd_pow p hwv.le).trans hn
  have h1 : p ^ i.factorization p ∣ n - i := Nat.dvd_sub hwn hwi
  have h2 : ¬ p ^ (i.factorization p + 1) ∣ n - i := by
    intro h
    have hn' : p ^ (i.factorization p + 1) ∣ n := (Nat.pow_dvd_pow p hwv).trans hn
    have h3 : p ^ (i.factorization p + 1) ∣ n - (n - i) := Nat.dvd_sub hn' h
    rw [Nat.sub_sub_self hin.le] at h3
    exact Nat.pow_succ_factorization_not_dvd hi0.ne' hp h3
  have hni : n - i ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    push Not at hc
    exact h2 ((hp.pow_dvd_iff_le_factorization hni).mpr hc)
  · exact (hp.pow_dvd_iff_le_factorization hni).mp h1

lemma desc_ne_zero {k n : ℕ} (hk : k ≤ n) : n.descFactorial k ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
  omega

lemma part2 (p n : ℕ) (hp : p.Prime) : ∀ k : ℕ, k < n → k < p ^ n.factorization p →
    (n.descFactorial (k + 1)).factorization p =
      n.factorization p + (k.factorial).factorization p := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hkn hk
    have ih' := ih (by omega) (by omega)
    rw [Nat.descFactorial_succ, Nat.factorization_mul (by omega) (desc_ne_zero (by omega)),
      Finsupp.add_apply, ih', Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero k), Finsupp.add_apply,
      val_sub p n (k + 1) hp (by omega) hk hkn]
    ring

lemma part3 (k n : ℕ) (hkn : k < n) :
    (n.descFactorial (k + 1) ∣ n.centralBinom ↔
      (∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
        p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n) ∧
      n.descFactorial (k + 1) ∣ n.centralBinom) := by
  refine ⟨fun h => ⟨fun p hp hk => ?_, h⟩, fun h => h.2⟩
  have hnm : p ^ n.factorization p * (n / p ^ n.factorization p) = n :=
    Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hm0 : 0 < n / p ^ n.factorization p := by
    rcases Nat.eq_zero_or_pos (n / p ^ n.factorization p) with h0 | h0
    · rw [h0, mul_zero] at hnm; omega
    · exact h0
  have hd0 : n.descFactorial (k + 1) ≠ 0 := desc_ne_zero (by omega)
  have hle : (n.descFactorial (k + 1)).factorization p ≤ (n.centralBinom).factorization p :=
    (Nat.factorization_le_iff_dvd hd0 (Nat.centralBinom_pos n).ne').mpr h p
  rw [part2 p n hp k hkn hk, part1 p n hp] at hle
  have hb : p ^ (((n / p ^ n.factorization p).centralBinom).factorization p) ≤
      2 * (n / p ^ n.factorization p) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  calc p ^ (2 * n.factorization p + (k.factorial).factorization p)
      = p ^ n.factorization p * p ^ (n.factorization p + (k.factorial).factorization p) := by
        rw [← pow_add]; ring_nf
    _ ≤ p ^ n.factorization p * p ^ (((n / p ^ n.factorization p).centralBinom).factorization p) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos hle)
    _ ≤ p ^ n.factorization p * (2 * (n / p ^ n.factorization p)) := Nat.mul_le_mul_left _ hb
    _ = 2 * (p ^ n.factorization p * (n / p ^ n.factorization p)) := by ring
    _ = 2 * n := by rw [hnm]

end A8E396R44

open A8E396R44 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 :=
  ⟨fun p k n hp hkn => ⟨part1 p n hp, fun hk => part2 p n hp k hkn hk⟩,
    fun k n hkn => part3 k n hkn⟩
