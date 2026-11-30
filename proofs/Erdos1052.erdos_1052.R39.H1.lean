import OMAReductions.R_Erdos1052_erdos_1052_R39

namespace A5E1052R39

lemma hle (x : ℕ) : x ^ 3 + x ≤ x ^ 4 + x ^ 2 + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 : x ^ 3 ≤ x ^ 4 := Nat.pow_le_pow_right hx (by norm_num)
    have h2 : x ≤ x ^ 2 := by nlinarith
    omega

lemma quint (x : ℕ) : 1 + x ^ 5 = (1 + x) * ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) := by
  zify [hle x]
  ring

lemma castR (x : ℕ) (R : Type*) [CommRing R] :
    (((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) : ℕ) : R) =
      (x : R) ^ 4 + (x : R) ^ 2 + 1 - ((x : R) ^ 3 + x) := by
  rw [Nat.cast_sub (hle x)]
  push_cast
  ring

lemma big (x : ℕ) (hx : 2 ≤ x) : 11 ≤ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) := by
  have h1 : 8 ≤ x ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
  have h2 : x ^ 4 = x * x ^ 3 := by ring
  have h3 : x ^ 2 = x * x := by ring
  have h4 : 2 * x ^ 3 ≤ x * x ^ 3 := Nat.mul_le_mul_right _ hx
  have h5 : 2 * x ≤ x * x := Nat.mul_le_mul_right _ hx
  omega

lemma dvd5_iff (x : ℕ) : 5 ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) ↔ x % 5 = 4 := by
  rw [← ZMod.natCast_eq_zero_iff, castR]
  have : ((x : ZMod 5) = 4) ↔ x % 5 = 4 := by
    rw [show (4 : ZMod 5) = ((4 : ℕ) : ZMod 5) by norm_num, ZMod.natCast_eq_natCast_iff']
  rw [← this]
  generalize (x : ZMod 5) = y
  revert y
  decide

lemma not25 (x : ℕ) : ¬ 25 ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) := by
  rw [← ZMod.natCast_eq_zero_iff, castR]
  generalize (x : ZMod 25) = y
  revert y
  decide

lemma fact5 (x : ℕ) : ((x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)).factorization 5 =
    if x % 5 = 4 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨M, hM⟩ := (dvd5_iff x).2 h
    have hM5 : ¬ 5 ∣ M := by
      rintro ⟨c, hc⟩
      exact not25 x ⟨c, by rw [hM, hc]; ring⟩
    have hM0 : M ≠ 0 := by
      rintro rfl
      exact hM5 (dvd_zero 5)
    rw [hM, Nat.factorization_mul (by norm_num) hM0, Finsupp.add_apply,
      Nat.Prime.factorization_self (by norm_num : Nat.Prime 5),
      Nat.factorization_eq_zero_of_not_dvd hM5]
  · exact Nat.factorization_eq_zero_of_not_dvd (fun hd => h ((dvd5_iff x).1 hd))

lemma z2 : ∀ y : ZMod 2, y ^ 4 + y ^ 2 + 1 - (y ^ 3 + y) ≠ 0 := by decide

lemma prime_div (x r : ℕ) (hr : r.Prime) (hd : r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x)) :
    r = 5 ∨ r % 10 = 1 := by
  haveI := Fact.mk hr
  have hz : (x : ZMod r) ^ 4 + (x : ZMod r) ^ 2 + 1 - ((x : ZMod r) ^ 3 + x) = 0 := by
    rw [← castR]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact z2 _ hz
  by_contra hcon
  push_neg at hcon
  obtain ⟨hr5, hr1⟩ := hcon
  have h10 : r % 10 = 3 ∨ r % 10 = 7 ∨ r % 10 = 9 := by
    have h2 : ¬ 2 ∣ r := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h).symm
    have h5 : ¬ 5 ∣ r := fun h => hr5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hr).1 h).symm
    omega
  set y := (x : ZMod r) with hy
  have hy5 : y ^ 5 = -1 := by linear_combination (y + 1) * hz
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0] at hy5
    have : (1 : ZMod r) = 0 := by linear_combination hy5
    exact one_ne_zero this
  have hferm := ZMod.pow_card_sub_one_eq_one hy0
  have hy10 : y ^ 10 = 1 := by
    calc y ^ 10 = (y ^ 5) ^ 2 := by ring
      _ = 1 := by rw [hy5]; ring
  have hym : y = -1 := by
    rcases h10 with h | h | h
    · obtain ⟨q, hq⟩ : ∃ q, r - 1 = 10 * q + 2 := ⟨(r - 1) / 10, by omega⟩
      rw [hq, pow_add, pow_mul, hy10, one_pow, one_mul] at hferm
      linear_combination hy5 - y * (y ^ 2 + 1) * hferm
    · obtain ⟨q, hq⟩ : ∃ q, r - 1 = 10 * q + 6 := ⟨(r - 1) / 10, by omega⟩
      rw [hq, pow_add, pow_mul, hy10, one_pow, one_mul] at hferm
      linear_combination y * hy5 - hferm
    · obtain ⟨q, hq⟩ : ∃ q, r - 1 = 10 * q + 8 := ⟨(r - 1) / 10, by omega⟩
      rw [hq, pow_add, pow_mul, hy10, one_pow, one_mul] at hferm
      have h3 : y ^ 3 = -1 := by linear_combination y ^ 3 * hy5 - hferm
      have h2 : y ^ 2 = 1 := by linear_combination y ^ 2 * h3 - hy5
      linear_combination h3 - y * h2
  rw [hym] at hz
  have h5 : ((5 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination hz
  rw [ZMod.natCast_eq_zero_iff] at h5
  exact hr5 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).1 h5)

lemma exists_prime (x : ℕ) (hx : 2 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) ∧ r % 10 = 1 := by
  have key : ∀ M, M ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) → ¬ 5 ∣ M → M ≠ 1 →
      ∃ r : ℕ, r.Prime ∧ r ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) ∧ r % 10 = 1 := by
    intro M hM h5 h1
    have hr := Nat.minFac_prime h1
    have hrd : M.minFac ∣ (x ^ 4 + x ^ 2 + 1) - (x ^ 3 + x) := (Nat.minFac_dvd M).trans hM
    refine ⟨M.minFac, hr, hrd, ?_⟩
    rcases prime_div x _ hr hrd with h | h
    · exfalso
      apply h5
      rw [← h]
      exact Nat.minFac_dvd M
    · exact h
  have hb := big x hx
  by_cases h : x % 5 = 4
  · obtain ⟨M, hM⟩ := (dvd5_iff x).2 h
    have hM5 : ¬ 5 ∣ M := by
      rintro ⟨c, hc⟩
      exact not25 x ⟨c, by rw [hM, hc]; ring⟩
    exact key M ⟨5, by rw [hM]; ring⟩ hM5 (by omega)
  · exact key _ dvd_rfl (fun hd => h ((dvd5_iff x).1 hd)) (by omega)

lemma part2 (n : ℕ) (hn : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h5 : ∃ p ∈ n.primeFactors, 5 ∣ n.factorization p) :
    ∃ r ∈ n.primeFactors, r % 10 = 1 ∧ 11 ≤ r := by
  obtain ⟨p, hp, b, hb⟩ := h5
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hb1 : 1 ≤ b := by omega
  have hx : 2 ≤ p ^ b :=
    calc 2 ≤ p := hpp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ b := Nat.pow_le_pow_right hpp.pos hb1
  obtain ⟨r, hr, hrd, hr10⟩ := exists_prime (p ^ b) hx
  have h1 : r ∣ 1 + p ^ n.factorization p := by
    rw [hb, show p ^ (5 * b) = (p ^ b) ^ 5 by rw [← pow_mul, mul_comm], quint]
    exact Dvd.dvd.mul_left hrd _
  have h2 : r ∣ 2 * n := by
    rw [← hprod]
    exact h1.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)
  have hr2 := hr.two_le
  rcases (Nat.Prime.dvd_mul hr).1 h2 with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    omega
  · exact ⟨r, Nat.mem_primeFactors.2 ⟨hr, h, hn.ne'⟩, hr10, by omega⟩

end A5E1052R39

open A5E1052R39 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R39.H1 :=
  ⟨fun x hx => ⟨quint x, fact5 x, fun r hr hd => prime_div x r hr hd, exists_prime x hx⟩,
    fun n hn hprod h5 => part2 n hn hprod h5⟩
