import OMAReductions.R_Erdos1052_erdos_1052_R44
import Mathlib

namespace A7E1052R44

lemma odd_part (a : ℕ) (ha : 1 ≤ a) :
    Odd (a / 2 ^ a.factorization 2) ∧ 1 + 2 ^ (2 ^ a.factorization 2) ∣ 1 + 2 ^ a := by
  have hcop := Nat.coprime_ordCompl Nat.prime_two (show a ≠ 0 by omega)
  have hodd : Odd (a / 2 ^ a.factorization 2) := Nat.coprime_two_left.mp hcop
  refine ⟨hodd, ?_⟩
  have e := Nat.ordProj_mul_ordCompl_eq_self a 2
  have h := hodd.nat_add_dvd_pow_add_pow 1 (2 ^ 2 ^ a.factorization 2)
  rw [one_pow, ← pow_mul, e] at h
  exact h

lemma ord_two_pow (r k : ℕ) [Fact r.Prime] (hr : r ≠ 2) (x : ZMod r)
    (hx : x ^ (2 ^ k) = -1) : 2 ^ (k + 1) ∣ r - 1 := by
  have h2 : (-1 : ZMod r) ≠ 1 := by
    have : 2 < r := lt_of_le_of_ne (Fact.out : r.Prime).two_le (Ne.symm hr)
    haveI : Fact (2 < r) := ⟨this⟩
    exact ZMod.neg_one_ne_one
  have hord : orderOf x = 2 ^ (k + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hx]; exact h2
    · rw [pow_succ, pow_mul, hx]; norm_num
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_pow (pow_ne_zero _ two_ne_zero)] at hx
    exact (neg_ne_zero.mpr one_ne_zero) hx.symm
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hx0

lemma partb (k b r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hd : r ∣ 1 + b ^ (2 ^ k)) :
    2 ^ (k + 1) ∣ r - 1 := by
  haveI := Fact.mk hr
  apply ord_two_pow r k hr2 (b : ZMod r)
  have h0 : ((1 + b ^ (2 ^ k) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  linear_combination h0

lemma lucas (k r : ℕ) (hk : 2 ≤ k) (hr : r.Prime) (hd : r ∣ 1 + 2 ^ (2 ^ k)) :
    2 ^ (k + 2) ∣ r - 1 ∧ 2 ^ (k + 2) + 1 ≤ r := by
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    omega
  have h1 := partb k 2 r hr hr2 hd
  have h8 : r % 8 = 1 := by
    have h8d : 8 ∣ 2 ^ (k + 1) := by
      have e8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [e8]; exact pow_dvd_pow 2 (by omega)
    have h8' := dvd_trans h8d h1
    have := hr.two_le
    omega
  obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_two_iff hr2).mpr (Or.inl h8)
  have hx : c ^ (2 ^ (k + 1)) = -1 := by
    have h0 : ((1 + 2 ^ (2 ^ k) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    rw [pow_succ', pow_mul, sq, ← hc]
    linear_combination h0
  have h2 : 2 ^ (k + 2) ∣ r - 1 := ord_two_pow r (k + 1) hr2 c hx
  refine ⟨h2, ?_⟩
  have := Nat.le_of_dvd (by have := hr.two_le; omega) h2
  omega

end A7E1052R44

open A7E1052R44 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R44.H1 := by
  refine ⟨fun a ha => odd_part a ha, fun k => ⟨fun b r hr hr2 hd => partb k b r hr hr2 hd,
    fun hk r hr hd => lucas k r hk hr hd⟩, ?_⟩
  intro n hn h2 hprod
  have hmem2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), by omega⟩
  have hdvd1 : 1 + 2 ^ (n.factorization 2) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem2
  have hF := (odd_part (n.factorization 2) h2).2
  have hFdvd := dvd_trans hF hdvd1
  have hpos : 0 < 2 ^ (2 ^ (n.factorization 2).factorization 2) := by positivity
  have hF1 : 1 + 2 ^ (2 ^ (n.factorization 2).factorization 2) ≠ 1 := by omega
  have hrp := Nat.minFac_prime hF1
  have hrF := Nat.minFac_dvd (1 + 2 ^ (2 ^ (n.factorization 2).factorization 2))
  have hr2 : Nat.minFac (1 + 2 ^ (2 ^ (n.factorization 2).factorization 2)) ≠ 2 := by
    intro h
    rw [h] at hrF
    have : 2 ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) := dvd_pow_self 2 (by positivity)
    omega
  have hcop : Nat.Coprime (Nat.minFac (1 + 2 ^ (2 ^ (n.factorization 2).factorization 2))) 2 :=
    (Nat.coprime_primes hrp Nat.prime_two).mpr hr2
  have hrn := hcop.dvd_of_dvd_mul_left (dvd_trans hrF hFdvd)
  have hrmem := Nat.mem_primeFactors.mpr ⟨hrp, hrn, by omega⟩
  have hb := partb _ 2 _ hrp hr2 hrF
  refine ⟨fun _ => ⟨_, hrmem, hb, ?_, hrF⟩, fun hk => ?_⟩
  · have := Nat.le_of_dvd (by have := hrp.two_le; omega) hb
    have := hrp.two_le
    omega
  · obtain ⟨h1, h2⟩ := lucas _ _ hk hrp hrF
    exact ⟨_, hrmem, h1, h2, hrF⟩
