import OMAReductions.R_oeis_a242222_R1

/-!
Step oeis-a242222.R1.H2: Moebius inversion for primitive roots in a finite sample.
For `x : ZMod p` with `x ≠ 0` of order `k ∣ N = p - 1`, `x ^ (N / d) = 1 ↔ d ∣ N / k`, so
`∑_{d ∣ N} μ(d) [x ^ (N / d) = 1] = [k = N]`; zero contributes nothing. Summing over the sample
and using `∑_{d ∣ N} μ(d) / d = φ(N) / N` (Moebius inversion of `∑_{d ∣ n} φ(d) = n`) gives the
identity.
-/

open scoped Classical

namespace A5A242222
open ArithmeticFunction

lemma sum_moebius_divisors (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun F : ArithmeticFunction ℤ => F m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp

lemma sum_moebius_div (N : ℕ) (hN : 0 < N) :
    (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) / d) = (N.totient : ℝ) / N := by
  have h := (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun n => (n.totient : ℝ))
    (g := fun n => (n : ℝ))).1 (fun n _ => by
      exact_mod_cast Nat.sum_totient n) N hN
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd
    positivity
  rw [Nat.cast_div hdN hd0]
  field_simp

lemma pointwise (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    (∑ d ∈ (p - 1).divisors, (ArithmeticFunction.moebius d : ℝ) * (if x ^ ((p - 1) / d) = 1 then 1 else 0)) =
      if IsPrimitiveRoot x (p - 1) then 1 else 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hN : 0 < p - 1 := by omega
  by_cases hx : x = 0
  · subst hx
    have hnp : ¬ IsPrimitiveRoot (0 : ZMod p) (p - 1) := by
      intro h
      have := h.pow_eq_one
      rw [zero_pow (by omega)] at this
      exact zero_ne_one this
    rw [if_neg hnp]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdN : d ∣ p - 1 := Nat.dvd_of_mem_divisors hd
    have hpos : 0 < (p - 1) / d := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_mem_divisors hd)
    rw [zero_pow hpos.ne', if_neg zero_ne_one]
    simp
  · have hxN : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
    have hk : orderOf x ∣ p - 1 := orderOf_dvd_of_pow_eq_one hxN
    obtain ⟨c, hc⟩ := hk
    have hkpos : 0 < orderOf x := by
      rcases Nat.eq_zero_or_pos (orderOf x) with h | h
      · rw [h, zero_mul] at hc; omega
      · exact h
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
    have key : ∀ d ∈ (p - 1).divisors, (x ^ ((p - 1) / d) = 1 ↔ d ∣ c) := by
      intro d hd
      have hdN : d ∣ p - 1 := Nat.dvd_of_mem_divisors hd
      rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_div_iff_mul_dvd hdN, hc, mul_comm d,
        Nat.mul_dvd_mul_iff_left hkpos]
    rw [Finset.sum_congr rfl fun d hd => by rw [if_congr (key d hd) rfl rfl]]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hcN : c ∣ p - 1 := ⟨orderOf x, by rw [hc, mul_comm]⟩
    rw [Nat.divisors_filter_dvd_of_dvd (by omega) hcN, sum_moebius_divisors]
    have : IsPrimitiveRoot x (p - 1) ↔ c = 1 := by
      rw [IsPrimitiveRoot.iff_orderOf]
      constructor
      · intro h
        have : orderOf x * c = orderOf x * 1 := by rw [← hc, mul_one, h]
        exact Nat.eq_of_mul_eq_mul_left hkpos this
      · intro h
        rw [hc, h, mul_one]
    simp only [this]

end A5A242222

theorem OMA.solution : OMA.R_oeis_a242222_R1.H2 := by
  intro p hp Q f N C
  have := Fact.mk hp
  have hN : 0 < N := by have := hp.two_le; omega
  have hC : ∀ d, C d = ∑ q ∈ Q, if f q ^ (N / d) = 1 then (1 : ℝ) else 0 := by
    intro d
    simp only [C, Finset.natCast_card_filter]
  have hsplit : (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * (C d - C 1 / d)) =
      (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * C d) -
        C 1 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hsplit, A5A242222.sum_moebius_div N hN]
  have hmain : (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * C d) =
      ((Q.filter fun q => IsPrimitiveRoot (f q) N).card : ℝ) := by
    simp_rw [hC, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.natCast_card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact A5A242222.pointwise p (f q)
  rw [hmain]
  ring
