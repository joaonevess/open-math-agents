import OMAReductions.R_Erdos1052_erdos_1052_R46
import Mathlib

namespace A8E1052R46

theorem phi_nat (y : ℕ) :
    (y + 1 - 1) * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 =
      y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 := by
  rw [Nat.add_sub_cancel]

theorem zmod49 : ∀ Y : ZMod 49, Y * ((Y + 1) ^ 5 + (Y + 1) ^ 3 + (Y + 1)) + 1 ≠ 0 := by
  decide

theorem zmod2 : ∀ Y : ZMod 2, Y * ((Y + 1) ^ 5 + (Y + 1) ^ 3 + (Y + 1)) + 1 ≠ 0 := by
  decide

theorem not49 (y : ℕ) : ¬ 49 ∣ y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff _ 49).mpr h
  push_cast at this
  exact zmod49 _ this

theorem not2 (y : ℕ) : ¬ 2 ∣ y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 := by
  intro h
  have := (ZMod.natCast_eq_zero_iff _ 2).mpr h
  push_cast at this
  exact zmod2 _ this

theorem prime_law (y r : ℕ) (hr : r.Prime) (h7 : r ≠ 7)
    (hd : r ∣ y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1) : r % 14 = 1 ∧ 29 ≤ r := by
  have := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact not2 y hd
  have h0 : ((y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at h0
  set Y : ZMod r := (y : ZMod r) with hY
  have h7' : (Y + 1) ^ 7 = -1 := by linear_combination (Y + 2) * h0
  have hne : (1 : ZMod r) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  have hX0 : Y + 1 ≠ 0 := by
    intro h
    rw [h] at h7'
    simp at h7'
  have h14 : (Y + 1) ^ 14 = 1 := by
    rw [show 14 = 7 * 2 by rfl, pow_mul, h7']
    ring
  have hfer : (Y + 1) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hX0
  have hg : (Y + 1) ^ Nat.gcd 14 (r - 1) = 1 := pow_gcd_eq_one.mpr ⟨h14, hfer⟩
  have hgd : Nat.gcd 14 (r - 1) ∣ 14 := Nat.gcd_dvd_left _ _
  have hcases : Nat.gcd 14 (r - 1) = 1 ∨ Nat.gcd 14 (r - 1) = 2 ∨ Nat.gcd 14 (r - 1) = 7 ∨
      Nat.gcd 14 (r - 1) = 14 := by
    have : Nat.gcd 14 (r - 1) ∈ Nat.divisors 14 :=
      Nat.mem_divisors.mpr ⟨hgd, by norm_num⟩
    have hdiv : Nat.divisors 14 = {1, 2, 7, 14} := by decide
    rw [hdiv] at this
    simpa using this
  have h14d : 14 ∣ r - 1 := by
    rcases hcases with h | h | h | h
    · exfalso
      rw [h, pow_one] at hg
      rw [hg, one_pow] at h7'
      exact hne h7'
    · exfalso
      rw [h] at hg
      have hX : Y + 1 = -1 := by
        have e : (Y + 1) ^ 7 = (Y + 1) * ((Y + 1) ^ 2) ^ 3 := by ring
        rw [e, hg] at h7'
        simpa using h7'
      have hY2 : Y = -2 := by linear_combination hX
      rw [hY2] at h0
      have h7z : ((7 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination h0
      rw [ZMod.natCast_eq_zero_iff] at h7z
      exact h7 ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h7z)
    · exfalso
      rw [h] at hg
      rw [hg] at h7'
      exact hne h7'
    · rw [← h]
      exact Nat.gcd_dvd_right _ _
  have hr1 := hr.two_le
  have hmod : r % 14 = 1 := by omega
  refine ⟨hmod, ?_⟩
  by_contra hlt
  push Not at hlt
  interval_cases r <;> first | omega | (norm_num at hr)

theorem big (y : ℕ) (hy : 1 ≤ y) :
    ∃ r : ℕ, r.Prime ∧ r ∣ y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 ∧ r % 14 = 1 ∧
      29 ≤ r := by
  set P := y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 with hP
  by_contra hno
  push Not at hno
  have hP0 : P ≠ 0 := by omega
  have hall : ∀ {d : ℕ}, d.Prime → d ∣ P → d = 7 := by
    intro d hd hdP
    by_contra hd7
    obtain ⟨h1, h2⟩ := prime_law y d hd hd7 hdP
    exact absurd (hno d hd hdP h1) (by omega)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd hP0 hall
  have hbig : 43 ≤ P := by
    have h1 : 0 < y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) := by positivity
    have h2 : 42 ≤ (y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1) := by
      have a1 : 32 ≤ (y + 1) ^ 5 := by
        calc 32 = 2 ^ 5 := by norm_num
          _ ≤ (y + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have a2 : 8 ≤ (y + 1) ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ (y + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    have : 42 ≤ y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) :=
      le_trans h2 (Nat.le_mul_of_pos_left _ (by omega))
    omega
  set k := P.primeFactorsList.length
  have hk : 2 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k <;> rw [hpow] at hbig <;> norm_num at hbig
  apply not49 y
  rw [← hP, hpow]
  have h49 := Nat.pow_dvd_pow 7 hk
  norm_num at h49
  exact h49

theorem part1 (x : ℕ) (hx : 1 ≤ x) :
    let phi14 := (x - 1) * (x ^ 5 + x ^ 3 + x) + 1
    1 + x ^ 7 = (1 + x) * phi14 ∧
    Nat.gcd (1 + x) phi14 ∣ 7 ∧
    ¬ 49 ∣ phi14 ∧
    (∀ r : ℕ, r.Prime → r ≠ 7 → r ∣ phi14 → r % 14 = 1 ∧ 29 ≤ r) ∧
    (2 ≤ x → ∃ r : ℕ, r.Prime ∧ r ∣ phi14 ∧ r % 14 = 1 ∧ 29 ≤ r) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  intro phi14
  have hphi : phi14 = y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 := phi_nat y
  rw [hphi]
  refine ⟨by ring, ?_, not49 y, fun r hr h7 hd => prime_law y r hr h7 hd,
    fun h2 => big y (by omega)⟩
  set g := Nat.gcd (1 + (y + 1)) (y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1)
  have h1 : (g : ℤ) ∣ ((1 + (y + 1) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (g : ℤ) ∣ ((y * ((y + 1) ^ 5 + (y + 1) ^ 3 + (y + 1)) + 1 : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  push_cast at h1 h2
  have h3 : (g : ℤ) ∣ 7 := by
    have e : (7 : ℤ) = ((y : ℤ) * (((y : ℤ) + 1) ^ 5 + ((y : ℤ) + 1) ^ 3 + ((y : ℤ) + 1)) + 1) -
        (1 + ((y : ℤ) + 1)) * (((y : ℤ) + 1) ^ 5 - 2 * ((y : ℤ) + 1) ^ 4 + 3 * ((y : ℤ) + 1) ^ 3 -
          4 * ((y : ℤ) + 1) ^ 2 + 5 * ((y : ℤ) + 1) - 6) := by ring
    rw [e]
    exact dvd_sub h2 (dvd_mul_of_dvd_left h1 _)
  exact_mod_cast h3

theorem part2 (n : ℕ) (hn : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (p : ℕ) (hp : p ∈ n.primeFactors) (h7 : 7 ∣ n.factorization p) :
    ∃ r ∈ n.primeFactors, r % 14 = 1 ∧ 29 ≤ r ∧ r ∣ 1 + p ^ n.factorization p := by
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p :=
    hpp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨t, ht⟩ := h7
  have ht1 : 1 ≤ t := by omega
  set x := p ^ t with hx
  have hx2 : 2 ≤ x := le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨r, hr, hrd, hr14, hr29⟩ := (part1 x (by omega)).2.2.2.2 hx2
  have hfac := (part1 x (by omega)).1
  have hpe : p ^ n.factorization p = x ^ 7 := by rw [ht, hx, ← pow_mul, mul_comm]
  have hrdiv : r ∣ 1 + p ^ n.factorization p := by
    rw [hpe, hfac]
    exact dvd_mul_of_dvd_right hrd _
  have hr2n : r ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans hrdiv (Finset.dvd_prod_of_mem _ hp)
  have hrn : r ∣ n := by
    have hcop : Nat.Coprime r 2 := by
      rw [Nat.coprime_primes hr Nat.prime_two]
      omega
    exact hcop.dvd_of_dvd_mul_left hr2n
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.ne'⟩, hr14, hr29, hrdiv⟩

end A8E1052R46

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R46.H1 :=
  ⟨fun x hx => A8E1052R46.part1 x hx,
    fun n hn hprod p hp h7 => A8E1052R46.part2 n hn hprod p hp h7⟩
