import OMAReductions.R_BalancedPrimes_balanced_primes_R1_H1_R1

open Finset ArithmeticFunction

namespace A5Bal2

/-- Proper prime powers below `N` are few: base at most `√N`, exponent at most `log₂ N`. -/
lemma card_ppow_le (N : ℕ) :
    ((Finset.range N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤
      (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
  have h := Finset.card_le_card_of_injOn (fun m => (m.minFac, m.factorization m.minFac))
    (s := (Finset.range N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime))
    (t := Finset.range (Nat.sqrt N + 1) ×ˢ Finset.range (Nat.log 2 N + 1)) ?_ ?_
  · simpa [Finset.card_product] using h
  · intro m hm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm
    obtain ⟨hmN, hpp, hnp⟩ := hm
    have hm1 : 1 < m := hpp.one_lt
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    constructor
    · have hsq := Nat.minFac_sq_le_self (by omega) hnp
      have : m.minFac ≤ Nat.sqrt N := Nat.le_sqrt'.2 (by omega)
      omega
    · have heq := hpp.minFac_pow_factorization_eq
      have h2 : 2 ^ m.factorization m.minFac ≤ m := by
        calc 2 ^ m.factorization m.minFac ≤ m.minFac ^ m.factorization m.minFac :=
              Nat.pow_le_pow_left (Nat.minFac_prime (by omega)).two_le _
          _ = m := heq
      have := Nat.le_log_of_pow_le (by norm_num) (le_trans h2 hmN.le)
      omega
  · intro m hm m' hm' hmm
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hm hm'
    simp only [Prod.mk.injEq] at hmm
    calc m = m.minFac ^ m.factorization m.minFac := hm.2.1.minFac_pow_factorization_eq.symm
      _ = m'.minFac ^ m'.factorization m'.minFac := by rw [hmm.2, hmm.1]
      _ = m' := hm'.2.1.minFac_pow_factorization_eq

lemma poly_le (j : ℕ) (hj : 40 ≤ j) : 24 * (2 * j + 4) ^ 5 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have hstep : (2 * (j + 1) + 4) ^ 5 ≤ 2 * (2 * j + 4) ^ 5 := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 6 := ⟨j - 6, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le (i ^ 5), Nat.zero_le (i ^ 4), Nat.zero_le (i ^ 3),
        Nat.zero_le (i ^ 2), Nat.zero_le i]
    calc 24 * (2 * (j + 1) + 4) ^ 5 ≤ 24 * (2 * (2 * j + 4) ^ 5) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (24 * (2 * j + 4) ^ 5) := by ring
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (j + 1) := by ring

lemma final (k : ℕ) (hk : 80 ≤ k) :
    3 * k * 2 ^ (k / 2 + 3) * (k + 3) * (k + 2) ^ 3 ≤ 2 ^ k := by
  set j := k / 2 with hj
  have hk2 : 2 * j ≤ k := by omega
  have hk3 : k ≤ 2 * j + 1 := by omega
  have hj40 : 40 ≤ j := by omega
  have hp := poly_le j hj40
  have h1 : 3 * k * (k + 3) * (k + 2) ^ 3 * 8 ≤ 24 * (2 * j + 4) ^ 5 := by
    have a1 : k ≤ 2 * j + 4 := by omega
    have a2 : k + 3 ≤ 2 * j + 4 := by omega
    have a3 : k + 2 ≤ 2 * j + 4 := by omega
    have b3 : (k + 2) ^ 3 ≤ (2 * j + 4) ^ 3 := Nat.pow_le_pow_left a3 3
    calc 3 * k * (k + 3) * (k + 2) ^ 3 * 8 = 24 * (k * ((k + 3) * (k + 2) ^ 3)) := by ring
      _ ≤ 24 * ((2 * j + 4) * ((2 * j + 4) * (2 * j + 4) ^ 3)) := by
        gcongr
      _ = 24 * (2 * j + 4) ^ 5 := by ring
  have h2 : 2 ^ j * 2 ^ j ≤ 2 ^ k := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 * k * 2 ^ (k / 2 + 3) * (k + 3) * (k + 2) ^ 3
      = (3 * k * (k + 3) * (k + 2) ^ 3 * 8) * 2 ^ j := by rw [pow_add]; ring
    _ ≤ (24 * (2 * j + 4) ^ 5) * 2 ^ j := Nat.mul_le_mul_right _ h1
    _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ hp
    _ ≤ 2 ^ k := h2

end A5Bal2

open A5Bal2

theorem OMA.solution : OMA.R_BalancedPrimes_balanced_primes_R1_H1_R1.H2 := by
  classical
  refine ⟨80, fun k hk => ?_⟩
  set N := 2 ^ (k + 1) + 13 with hN
  set PP := (Finset.range N).filter (fun m => IsPrimePow m ∧ ¬ m.Prime) with hPP
  set Bad := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
          (fun p => (p % 30 = 1 ∨ p % 30 = 7 ∨ p % 30 = 11 ∨ p % 30 = 17) ∧
            ¬ (Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Nat.Prime (p + 12))) with hBad
  set f : ℕ → ℝ := fun p => vonMangoldt p * vonMangoldt (p + 6) * vonMangoldt (p + 12) with hf
  show (k : ℝ) * ∑ p ∈ Bad, f p ≤ 2 ^ k
  have hk10 : 10 ≤ k := by omega
  -- each term is at most (k+2)^3
  have hΛ : ∀ m : ℕ, m < 2 ^ (k + 2) → vonMangoldt m ≤ (k : ℝ) + 2 := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp; positivity
    have h1 : vonMangoldt m ≤ Real.log m := vonMangoldt_le_log
    have h2 : Real.log m ≤ Real.log ((2 : ℝ) ^ (k + 2)) :=
      Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hm.le)
    rw [Real.log_pow] at h2
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast at h2
    nlinarith
  have h16 : 16 ≤ 2 ^ (k + 1) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : 2 ^ (k + 1) + 13 < 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    omega
  have hterm : ∀ p ∈ Bad, f p ≤ ((k : ℝ) + 2) ^ 3 := by
    intro p hp
    simp only [hBad, Finset.mem_filter, Finset.mem_Ico] at hp
    have e1 := hΛ p (by omega)
    have e2 := hΛ (p + 6) (by omega)
    have e3 := hΛ (p + 12) (by omega)
    have n1 : 0 ≤ vonMangoldt p := vonMangoldt_nonneg
    have n2 : 0 ≤ vonMangoldt (p + 6) := vonMangoldt_nonneg
    have n3 : 0 ≤ vonMangoldt (p + 12) := vonMangoldt_nonneg
    simp only [hf]
    calc vonMangoldt p * vonMangoldt (p + 6) * vonMangoldt (p + 12)
        ≤ ((k : ℝ) + 2) * ((k : ℝ) + 2) * ((k : ℝ) + 2) := by
          apply mul_le_mul (mul_le_mul e1 e2 n2 (by positivity)) e3 n3 (by positivity)
      _ = ((k : ℝ) + 2) ^ 3 := by ring
  have hnn : ∀ p, 0 ≤ f p := fun p => by
    simp only [hf]
    exact mul_nonneg (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) vonMangoldt_nonneg
  -- the support of f on Bad meets a proper prime power
  have hsupp : Bad.filter (fun p => f p ≠ 0) ⊆
      PP ∪ PP.image (fun m => m - 6) ∪ PP.image (fun m => m - 12) := by
    intro p hp
    simp only [Finset.mem_filter, hBad, Finset.mem_Ico] at hp
    obtain ⟨⟨⟨_, hp2⟩, _, hnot⟩, hfp⟩ := hp
    simp only [hf] at hfp
    have a1 : vonMangoldt p ≠ 0 := fun h => hfp (by rw [h]; ring)
    have a2 : vonMangoldt (p + 6) ≠ 0 := fun h => hfp (by rw [h]; ring)
    have a3 : vonMangoldt (p + 12) ≠ 0 := fun h => hfp (by rw [h]; ring)
    rw [vonMangoldt_ne_zero_iff] at a1 a2 a3
    simp only [Finset.mem_union, Finset.mem_image, hPP, Finset.mem_filter, Finset.mem_range]
    by_cases q1 : p.Prime
    · by_cases q2 : (p + 6).Prime
      · have q3 : ¬ (p + 12).Prime := fun h => hnot ⟨q1, q2, h⟩
        right
        exact ⟨p + 12, ⟨by omega, a3, q3⟩, by omega⟩
      · left; right
        exact ⟨p + 6, ⟨by omega, a2, q2⟩, by omega⟩
    · left; left
      exact ⟨by omega, a1, q1⟩
  have hcardPP := card_ppow_le N
  have hsqrt : Nat.sqrt N + 1 ≤ 2 ^ (k / 2 + 3) := by
    have hs : Nat.sqrt N < 2 ^ (k / 2 + 2) := by
      rw [Nat.sqrt_lt']
      rw [← pow_mul]
      have : 2 ^ (k + 3) ≤ 2 ^ ((k / 2 + 2) * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_add, pow_add]; ring
      omega
    have : 2 ^ (k / 2 + 3) = 2 * 2 ^ (k / 2 + 2) := by rw [pow_succ]; ring
    omega
  have hlog : Nat.log 2 N + 1 ≤ k + 3 := by
    have : Nat.log 2 N < k + 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  have hcardS : (Bad.filter (fun p => f p ≠ 0)).card ≤ 3 * (2 ^ (k / 2 + 3) * (k + 3)) := by
    calc (Bad.filter (fun p => f p ≠ 0)).card
        ≤ (PP ∪ PP.image (fun m => m - 6) ∪ PP.image (fun m => m - 12)).card :=
          Finset.card_le_card hsupp
      _ ≤ PP.card + PP.card + PP.card := by
          refine (Finset.card_union_le _ _).trans ?_
          refine Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add le_rfl Finset.card_image_le)) Finset.card_image_le
      _ ≤ 3 * (2 ^ (k / 2 + 3) * (k + 3)) := by
          have : PP.card ≤ 2 ^ (k / 2 + 3) * (k + 3) :=
            hcardPP.trans (Nat.mul_le_mul hsqrt hlog)
          omega
  have hsum : ∑ p ∈ Bad, f p ≤ ((3 * (2 ^ (k / 2 + 3) * (k + 3)) : ℕ) : ℝ) * ((k : ℝ) + 2) ^ 3 := by
    rw [← Finset.sum_filter_ne_zero]
    calc ∑ p ∈ Bad.filter (fun p => f p ≠ 0), f p
        ≤ ∑ p ∈ Bad.filter (fun p => f p ≠ 0), ((k : ℝ) + 2) ^ 3 :=
          Finset.sum_le_sum fun p hp => hterm p (Finset.mem_filter.1 hp).1
      _ = ((Bad.filter (fun p => f p ≠ 0)).card : ℝ) * ((k : ℝ) + 2) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((3 * (2 ^ (k / 2 + 3) * (k + 3)) : ℕ) : ℝ) * ((k : ℝ) + 2) ^ 3 := by
          gcongr
  have hfin := final k hk
  have hfinR : ((3 * k * 2 ^ (k / 2 + 3) * (k + 3) * (k + 2) ^ 3 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast hfin
  push_cast at hfinR hsum
  have hk0 : (0 : ℝ) ≤ k := by positivity
  calc (k : ℝ) * ∑ p ∈ Bad, f p
      ≤ (k : ℝ) * (3 * (2 ^ (k / 2 + 3) * ((k : ℝ) + 3)) * ((k : ℝ) + 2) ^ 3) :=
        mul_le_mul_of_nonneg_left hsum hk0
    _ = 3 * k * 2 ^ (k / 2 + 3) * ((k : ℝ) + 3) * ((k : ℝ) + 2) ^ 3 := by ring
    _ ≤ 2 ^ k := hfinR

