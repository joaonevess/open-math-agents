import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1
import Mathlib

namespace A7E891

theorem pow3_mod80 (j : ℕ) :
    3 ^ j % 80 = 1 ∨ 3 ^ j % 80 = 3 ∨ 3 ^ j % 80 = 9 ∨ 3 ^ j % 80 = 27 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    omega

theorem pow3_mod8 (j : ℕ) : 3 ^ j % 8 = 1 ∨ 3 ^ j % 8 = 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    omega

theorem two_pow_add_one (m j : ℕ) (h : 2 ^ m + 1 = 3 ^ j) : m ≤ 3 := by
  by_contra hm
  push Not at hm
  have h16 : 16 ∣ 2 ^ m := by
    have := Nat.pow_dvd_pow 2 (show 4 ≤ m by omega)
    simpa using this
  have h80 := pow3_mod80 j
  have h5 : ¬ 5 ∣ 2 ^ m := fun hd => by
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num) hd
    omega
  omega

theorem two_pow_sub_one (m j : ℕ) (h : 2 ^ m = 3 ^ j + 1) : m ≤ 2 := by
  by_contra hm
  push Not at hm
  have h8 : 8 ∣ 2 ^ m := by
    have := Nat.pow_dvd_pow 2 (show 3 ≤ m by omega)
    simpa using this
  have := pow3_mod8 j
  omega

theorem sq_plus_one (y s : ℕ) (h3 : 3 ∣ s) (h : y ^ 2 + 1 = s) : False := by
  have hm := Nat.pow_mod y 2 3
  rcases (show y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 by omega) with h0 | h0 | h0 <;>
    rw [h0] at hm <;> norm_num at hm <;> omega

theorem sq_case (a b y : ℕ) (ha : 0 < a) (hb : 0 < b) (hs : 288 < 2 ^ a * 3 ^ b)
    (h : y ^ 2 = 2 ^ a * 3 ^ b + 1) : False := by
  have hcop2 : ∀ C : ℕ, C ∣ 2 ^ a * 3 ^ b → ¬ 2 ∣ C → ∃ j, C = 3 ^ j := by
    intro C hC hC2
    have hcop : Nat.Coprime C (2 ^ a) :=
      Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hC2).symm
    have : C ∣ 3 ^ b := hcop.dvd_of_dvd_mul_left hC
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 this
    exact ⟨j, hj⟩
  have hcop3 : ∀ C : ℕ, C ∣ 2 ^ a * 3 ^ b → ¬ 3 ∣ C → ∃ i, C = 2 ^ i := by
    intro C hC hC3
    have hcop : Nat.Coprime C (3 ^ b) :=
      Nat.Coprime.pow_right b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hC3).symm
    have : C ∣ 2 ^ a := hcop.dvd_of_dvd_mul_right hC
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 this
    exact ⟨i, hi⟩
  set s := 2 ^ a * 3 ^ b with hsdef
  cases y with
  | zero => simp at h
  | succ t =>
    have hts : t * (t + 2) = s := by nlinarith
    have hA : t ∣ s := ⟨t + 2, hts.symm⟩
    have hB : t + 2 ∣ s := ⟨t, by rw [← hts]; ring⟩
    have ht17 : 17 ≤ t := by nlinarith
    by_cases h3t : 3 ∣ t
    · have h3t2 : ¬ 3 ∣ t + 2 := by omega
      obtain ⟨i, hi⟩ := hcop3 (t + 2) hB h3t2
      cases i with
      | zero => simp at hi <;> omega
      | succ i' =>
        rw [pow_succ] at hi
        have hi0 : i' ≠ 0 := by
          rintro rfl
          simp at hi <;> omega
        have h2i : 2 ∣ 2 ^ i' := dvd_pow_self 2 hi0
        have hpos : 1 ≤ 2 ^ i' := Nat.one_le_two_pow
        have hC : 2 ^ i' - 1 ∣ s := by
          have : 2 ^ i' - 1 ∣ t := ⟨2, by omega⟩
          exact this.trans hA
        have hodd : ¬ 2 ∣ 2 ^ i' - 1 := by omega
        obtain ⟨j, hj⟩ := hcop2 _ hC hodd
        have hle := two_pow_sub_one i' j (by omega)
        have : 2 ^ i' ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
        omega
    · obtain ⟨i, hi⟩ := hcop3 t hA h3t
      cases i with
      | zero => simp at hi; omega
      | succ i' =>
        rw [pow_succ] at hi
        have hi0 : i' ≠ 0 := by
          rintro rfl
          simp at hi
          omega
        have h2i : 2 ∣ 2 ^ i' := dvd_pow_self 2 hi0
        have hC : 2 ^ i' + 1 ∣ s := by
          have : 2 ^ i' + 1 ∣ t + 2 := ⟨2, by omega⟩
          exact this.trans hB
        have hodd : ¬ 2 ∣ 2 ^ i' + 1 := by omega
        obtain ⟨j, hj⟩ := hcop2 _ hC hodd
        have hle := two_pow_add_one i' j hj
        have : 2 ^ i' ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hle
        omega

theorem odd_core (x : ℤ) (r a b : ℕ) (hrp : r.Prime) (hr3 : 3 ≤ r) (hx : 5 ≤ |x|)
    (ha : 0 < a) (hb : 0 < b) (h : (x ^ r - 1).natAbs = 2 ^ a * 3 ^ b) : False := by
  have hrodd : Odd r := hrp.odd_of_ne_two (by omega)
  have hG : (∑ i ∈ Finset.range r, x ^ i) * (x - 1) = x ^ r - 1 := geom_sum_mul x r
  set G := ∑ i ∈ Finset.range r, x ^ i with hGdef
  have hGd : G ∣ x ^ r - 1 := Dvd.intro _ hG
  have h2 : ((2:ℕ):ℤ) ∣ x ^ r - 1 := by
    rw [Int.ofNat_dvd_left, h]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') _
  have h3 : ((3:ℕ):ℤ) ∣ x ^ r - 1 := by
    rw [Int.ofNat_dvd_left, h]
    exact Dvd.dvd.mul_left (dvd_pow_self 3 hb.ne') _
  -- x is odd
  have hz2 : (x : ZMod 2) ^ r = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ r - 1) 2).2 h2
    push_cast at this
    exact sub_eq_zero.1 this
  have hx2 : (x : ZMod 2) = 1 := by
    have hm : ((x % 2 : ℤ) : ZMod 2) = (x : ZMod 2) := by exact_mod_cast ZMod.intCast_mod x 2
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with h0 | h1
    · rw [h0, Int.cast_zero] at hm
      rw [← hm, zero_pow hrp.ne_zero] at hz2
      exact absurd hz2 (by decide)
    · rw [h1, Int.cast_one] at hm
      exact hm.symm
  -- x is 1 mod 3
  have hz3 : (x : ZMod 3) ^ r = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ r - 1) 3).2 h3
    push_cast at this
    exact sub_eq_zero.1 this
  have hxm3 : x % 3 = 1 := by
    have hm : ((x % 3 : ℤ) : ZMod 3) = (x : ZMod 3) := by exact_mod_cast ZMod.intCast_mod x 3
    rcases (show x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 by omega) with h0 | h1 | h2'
    · rw [h0, Int.cast_zero] at hm
      rw [← hm, zero_pow hrp.ne_zero] at hz3
      exact absurd hz3 (by decide)
    · exact h1
    · rw [h2'] at hm
      have hneg : ((2:ℤ) : ZMod 3) = -1 := by decide
      rw [hneg] at hm
      rw [← hm, hrodd.neg_one_pow] at hz3
      exact absurd hz3 (by decide)
  have hx3 : (x : ZMod 3) = 1 := by
    have hm : ((x % 3 : ℤ) : ZMod 3) = (x : ZMod 3) := by exact_mod_cast ZMod.intCast_mod x 3
    rw [hxm3, Int.cast_one] at hm
    exact hm.symm
  -- G mod 2 and mod 3
  have hG2z : (G : ZMod 2) = (r : ZMod 2) := by
    rw [hGdef]
    push_cast
    rw [hx2]
    simp
  have hG3z : (G : ZMod 3) = (r : ZMod 3) := by
    rw [hGdef]
    push_cast
    rw [hx3]
    simp
  have hG2 : ¬ ((2:ℕ):ℤ) ∣ G := by
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd G 2).2 hd
    rw [hG2z, ZMod.natCast_eq_zero_iff] at h0
    exact (Nat.not_even_iff_odd.2 hrodd) (even_iff_two_dvd.2 h0)
  -- |G| divides 2^a 3^b and is odd, so it is a power of 3
  have hg : G.natAbs ∣ 2 ^ a * 3 ^ b := by
    rw [← h]
    exact Int.natAbs_dvd_natAbs.2 hGd
  have hg2 : ¬ 2 ∣ G.natAbs := fun hd => hG2 (Int.ofNat_dvd_left.2 hd)
  have hcop : Nat.Coprime G.natAbs (2 ^ a) :=
    Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hg2).symm
  obtain ⟨c, _, hc⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (hcop.dvd_of_dvd_mul_left hg)
  have hc1 : c ≤ 1 := by
    by_contra hc2
    push Not at hc2
    have h9 : 9 ∣ G.natAbs := by
      rw [hc]
      have := Nat.pow_dvd_pow 3 (show 2 ≤ c by omega)
      simpa using this
    have h3G : 3 ∣ G.natAbs := (show 3 ∣ 9 by norm_num).trans h9
    have h3Gz := (ZMod.intCast_zmod_eq_zero_iff_dvd G 3).2 (Int.ofNat_dvd_left.2 h3G)
    rw [hG3z, ZMod.natCast_eq_zero_iff] at h3Gz
    have hr3' : r = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).1 h3Gz).symm
    have hGe : G = 1 + x + x ^ 2 := by
      rw [hGdef, hr3']
      simp [Finset.sum_range_succ]
    have h9z : ((9:ℕ):ℤ) ∣ G := Int.ofNat_dvd_left.2 h9
    obtain ⟨t, ht⟩ : ∃ t, x = 3 * t + 1 := ⟨x / 3, by omega⟩
    have hGt : G = 9 * (t ^ 2 + t) + 3 := by rw [hGe, ht]; ring
    rw [hGt] at h9z
    push_cast at h9z
    omega
  have hgle : G.natAbs ≤ 3 := by
    rw [hc]
    calc 3 ^ c ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) hc1
      _ = 3 := by norm_num
  have hGabs : |G| ≤ 3 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hgle
  -- size
  have hmul : |G| * |x - 1| = |x ^ r - 1| := by rw [← abs_mul, hG]
  have hlow : |x| ^ r - 1 ≤ |x ^ r - 1| := by
    have := abs_sub_abs_le_abs_sub (x ^ r) 1
    rw [abs_pow, abs_one] at this
    exact this
  have hx1 : (1:ℤ) ≤ |x| := by linarith
  have hpow : |x| ^ 3 ≤ |x| ^ r := pow_le_pow_right₀ hx1 hr3
  have hsub : |x - 1| ≤ |x| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  have hprod : |G| * |x - 1| ≤ 3 * (|x| + 1) :=
    mul_le_mul hGabs hsub (abs_nonneg _) (by norm_num)
  have h55 := mul_le_mul hx hx (by norm_num) (by linarith)
  have hsq : (25:ℤ) ≤ |x| ^ 2 := by nlinarith
  have hcube : 25 * |x| ≤ |x| ^ 3 := by
    have := mul_le_mul_of_nonneg_left hsq (abs_nonneg x)
    calc 25 * |x| = |x| * 25 := by ring
      _ ≤ |x| * |x| ^ 2 := this
      _ = |x| ^ 3 := by ring
  linarith

end A7E891

theorem OMA.solution : OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H3_R1_H1_R1.H1 := by
  intro a b ha hb hs q hq hpp
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff q).1 hpp
  have h2s : 2 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_right (dvd_pow_self 2 ha.ne') _
  have h3s : 3 ∣ 2 ^ a * 3 ^ b := Dvd.dvd.mul_left (dvd_pow_self 3 hb.ne') _
  have hpq : p ∣ q := by rw [← hpk]; exact dvd_pow_self p hk.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases hq with hq | hq <;> omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    rcases hq with hq | hq <;> omega
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by omega) with h | h | h | h
    · exact absurd h hp2
    · exact absurd h hp3
    · subst h; exact absurd hp (by decide)
    · exact h
  by_cases hk1 : k = 1
  · subst hk1
    rw [pow_one] at hpk
    rw [← hpk]
    exact hp
  exfalso
  rcases Nat.even_or_odd k with ⟨l, hl⟩ | hko
  · have hq2 : q = (p ^ l) ^ 2 := by rw [← hpk, hl, ← pow_mul]; ring_nf
    rcases hq with hq | hq
    · exact A7E891.sq_plus_one (p ^ l) _ h3s (by omega)
    · exact A7E891.sq_case a b (p ^ l) ha hb hs (by omega)
  · have hrp : (Nat.minFac k).Prime := Nat.minFac_prime hk1
    have hrk : Nat.minFac k ∣ k := Nat.minFac_dvd k
    have hr2 : Nat.minFac k ≠ 2 := by
      intro h2
      rw [h2] at hrk
      exact (Nat.not_even_iff_odd.2 hko) (even_iff_two_dvd.2 hrk)
    have hr3 : 3 ≤ Nat.minFac k := by have := hrp.two_le; omega
    obtain ⟨e, he⟩ := hrk
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at he; omega
      · exact h0
    have hzq : (p ^ e) ^ Nat.minFac k = q := by rw [← pow_mul, mul_comm, ← he, hpk]
    have hz5 : 5 ≤ p ^ e := le_trans hp5 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he1)
    have hz5' : (5:ℤ) ≤ ((p ^ e : ℕ) : ℤ) := by exact_mod_cast hz5
    have hodd : Odd (Nat.minFac k) := hrp.odd_of_ne_two hr2
    rcases hq with hq | hq
    · have hs1 : 1 ≤ 2 ^ a * 3 ^ b := by omega
      have hcast : (((p ^ e : ℕ) : ℤ)) ^ Nat.minFac k = ((2 ^ a * 3 ^ b : ℕ) : ℤ) - 1 := by
        have : (((p ^ e) ^ Nat.minFac k : ℕ) : ℤ) = ((2 ^ a * 3 ^ b - 1 : ℕ) : ℤ) := by
          rw [hzq, hq]
        rw [Nat.cast_sub hs1] at this
        push_cast at this ⊢
        linarith
      refine A7E891.odd_core (-(((p ^ e : ℕ) : ℤ))) (Nat.minFac k) a b hrp hr3 ?_ ha hb ?_
      · rw [abs_neg, Nat.abs_cast]
        exact hz5'
      · rw [hodd.neg_pow, hcast,
          show -(((2 ^ a * 3 ^ b : ℕ) : ℤ) - 1) - 1 = -(((2 ^ a * 3 ^ b : ℕ) : ℤ)) by ring,
          Int.natAbs_neg, Int.natAbs_natCast]
    · have hcast : (((p ^ e : ℕ) : ℤ)) ^ Nat.minFac k = ((2 ^ a * 3 ^ b : ℕ) : ℤ) + 1 := by
        have : (((p ^ e) ^ Nat.minFac k : ℕ) : ℤ) = ((2 ^ a * 3 ^ b + 1 : ℕ) : ℤ) := by
          rw [hzq, hq]
        push_cast at this ⊢
        linarith
      refine A7E891.odd_core (((p ^ e : ℕ) : ℤ)) (Nat.minFac k) a b hrp hr3 ?_ ha hb ?_
      · rw [Nat.abs_cast]
        exact hz5'
      · rw [hcast, show ((2 ^ a * 3 ^ b : ℕ) : ℤ) + 1 - 1 = ((2 ^ a * 3 ^ b : ℕ) : ℤ) by ring,
          Int.natAbs_natCast]
