import OMAReductions.R_Erdos1052_erdos_1052_R37
import Mathlib

namespace A5E1052R37

lemma cube (x : ℕ) : 1 + x ^ 3 = (1 + x) * (x ^ 2 - x + 1) := by
  have h : x ≤ x ^ 2 := by nlinarith
  zify [h]
  ring

lemma phi_eq (x : ℕ) :
    (∃ t, x = 3 * t ∧ x ^ 2 - x + 1 = 9 * t ^ 2 - 3 * t + 1 ∧ t ≤ t ^ 2) ∨
    (∃ t, x = 3 * t + 1 ∧ x ^ 2 - x + 1 = 9 * t ^ 2 + 3 * t + 1) ∨
    (∃ t, x = 3 * t + 2 ∧ x ^ 2 - x + 1 = 3 * (3 * t ^ 2 + 3 * t + 1)) := by
  obtain ⟨t, ht | ht | ht⟩ : ∃ t, x = 3 * t ∨ x = 3 * t + 1 ∨ x = 3 * t + 2 := ⟨x / 3, by omega⟩
  · left
    refine ⟨t, ht, ?_, by nlinarith⟩
    subst ht
    have h : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
    rw [h]
  · right; left
    refine ⟨t, ht, ?_⟩
    subst ht
    have h : (3 * t + 1) ^ 2 = 9 * t ^ 2 + 6 * t + 1 := by ring
    rw [h]
    omega
  · right; right
    refine ⟨t, ht, ?_⟩
    subst ht
    have h : (3 * t + 2) ^ 2 = 9 * t ^ 2 + 12 * t + 4 := by ring
    rw [h]
    omega

lemma odd_phi (x : ℕ) : ¬ 2 ∣ x ^ 2 - x + 1 := by
  obtain ⟨t, rfl | rfl⟩ := Nat.even_or_odd' x
  · have h : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [h]
    omega
  · have h : (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 := by ring
    rw [h]
    omega

lemma fact3 (x : ℕ) : (x ^ 2 - x + 1).factorization 3 = if x % 3 = 2 then 1 else 0 := by
  rcases phi_eq x with ⟨t, ht, he, hs⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · rw [if_neg (by omega), he]
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  · rw [if_neg (by omega), he]
    apply Nat.factorization_eq_zero_of_not_dvd
    omega
  · rw [if_pos (by omega), he,
      Nat.factorization_mul (show (3 : ℕ) ≠ 0 by norm_num)
        (show 3 * t ^ 2 + 3 * t + 1 ≠ 0 by omega),
      Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 3 * t ^ 2 + 3 * t + 1 by omega)]

lemma prime_div (x r : ℕ) (hr : r.Prime) (hd : r ∣ x ^ 2 - x + 1) : r = 3 ∨ r % 6 = 1 := by
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact odd_phi x hd
  by_contra hcon
  push_neg at hcon
  obtain ⟨hr3, hr1⟩ := hcon
  have hr5 : r % 6 = 5 := by
    have h2 : ¬ 2 ∣ r := fun h => hr2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).1 h).symm
    have h3 : ¬ 3 ∣ r := fun h => hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 h).symm
    omega
  haveI := Fact.mk hr
  have hle : x ≤ x ^ 2 := by nlinarith
  have hz : (x : ZMod r) ^ 2 - x + 1 = 0 := by
    have h0 : ((x ^ 2 - x + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    push_cast [hle] at h0
    exact h0
  have hx3 : (x : ZMod r) ^ 3 = -1 := by linear_combination ((x : ZMod r) + 1) * hz
  have hx0 : (x : ZMod r) ≠ 0 := by
    intro h0
    rw [h0] at hz
    simp at hz
  have hferm := ZMod.pow_card_sub_one_eq_one hx0
  obtain ⟨q, hq⟩ : ∃ q, r - 1 = 6 * q + 4 := ⟨(r - 1) / 6, by omega⟩
  have hx6 : (x : ZMod r) ^ 6 = 1 := by
    calc (x : ZMod r) ^ 6 = ((x : ZMod r) ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hx3]; ring
  rw [hq, pow_add, pow_mul, hx6, one_pow, one_mul] at hferm
  have hxm : (x : ZMod r) = -1 := by
    have h4 : (x : ZMod r) ^ 4 = (x : ZMod r) ^ 3 * x := by ring
    rw [h4, hx3] at hferm
    linear_combination -hferm
  rw [hxm] at hz
  have h3 : ((3 : ℕ) : ZMod r) = 0 := by
    push_cast
    linear_combination hz
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h3)

lemma exists_prime (x : ℕ) (hx : 3 ≤ x) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1 := by
  have key : ∀ M, M ∣ x ^ 2 - x + 1 → ¬ 3 ∣ M → M ≠ 1 →
      ∃ r : ℕ, r.Prime ∧ r ∣ x ^ 2 - x + 1 ∧ r % 6 = 1 := by
    intro M hM h3 h1
    have hr := Nat.minFac_prime h1
    have hrd : M.minFac ∣ x ^ 2 - x + 1 := (Nat.minFac_dvd M).trans hM
    refine ⟨M.minFac, hr, hrd, ?_⟩
    rcases prime_div x _ hr hrd with h | h
    · exfalso
      apply h3
      rw [← h]
      exact Nat.minFac_dvd M
    · exact h
  rcases phi_eq x with ⟨t, ht, he, hs⟩ | ⟨t, ht, he⟩ | ⟨t, ht, he⟩
  · exact key _ dvd_rfl (by rw [he]; omega) (by rw [he]; omega)
  · have : 1 ≤ t := by omega
    exact key _ dvd_rfl (by rw [he]; omega) (by rw [he]; omega)
  · have : 1 ≤ t := by omega
    have hs : t ≤ t ^ 2 := by nlinarith
    exact key (3 * t ^ 2 + 3 * t + 1) (by rw [he]; exact Dvd.intro_left 3 rfl) (by omega)
      (by omega)

lemma part2 (n : ℕ) (hn : 0 < n) (h4 : 4 ≤ n.factorization 2)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h3 : 3 ∣ n.factorization 2 ∨ ∃ p ∈ n.primeFactors.erase 2, 3 ∣ n.factorization p) :
    ∃ r ∈ n.primeFactors, r % 6 = 1 := by
  obtain ⟨p, hp, b, hb, hx⟩ : ∃ p ∈ n.primeFactors, ∃ b, n.factorization p = 3 * b ∧ 3 ≤ p ^ b := by
    rcases h3 with h | ⟨p, hp, h⟩
    · obtain ⟨b, hb⟩ := h
      refine ⟨2, ?_, b, hb, ?_⟩
      · rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.ne'⟩
      · have : 2 ≤ b := by omega
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) this
    · obtain ⟨b, hb⟩ := h
      have hp' := Finset.mem_of_mem_erase hp
      have hp2 := Finset.ne_of_mem_erase hp
      have hpp := Nat.prime_of_mem_primeFactors hp'
      have hpos : 0 < n.factorization p :=
        hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp')
      refine ⟨p, hp', b, hb, ?_⟩
      have hp3 : 3 ≤ p := by
        have := hpp.two_le
        omega
      have hb1 : 1 ≤ b := by omega
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ b := Nat.pow_le_pow_right hpp.pos hb1
  obtain ⟨r, hr, hrd, hr6⟩ := exists_prime (p ^ b) hx
  have h1 : r ∣ 1 + p ^ n.factorization p := by
    rw [hb, show p ^ (3 * b) = (p ^ b) ^ 3 by rw [← pow_mul, mul_comm], cube]
    exact Dvd.dvd.mul_left hrd _
  have h2 : r ∣ 2 * n := by
    rw [← hprod]
    exact h1.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)
  rcases (Nat.Prime.dvd_mul hr).1 h2 with h | h
  · have := Nat.le_of_dvd (by norm_num) h
    have := hr.two_le
    omega
  · exact ⟨r, Nat.mem_primeFactors.2 ⟨hr, h, hn.ne'⟩, hr6⟩

end A5E1052R37

open A5E1052R37 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R37.H1 :=
  ⟨fun x _ => ⟨cube x, fact3 x, fun r hr hd => prime_div x r hr hd, fun h3 => exists_prime x h3⟩,
    fun n hn h4 hprod h3 => part2 n hn h4 hprod h3⟩
