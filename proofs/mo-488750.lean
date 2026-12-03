import OMAStatements.S_mo_488750


namespace ZA488750
open Finset

lemma two_pow_le_card_divisors (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have hp' := Nat.mem_primeFactors.mp hp
      have := hp'.1.factorization_pos_of_dvd hn hp'.2.1
      omega

lemma sum_card_divisors (N : ℕ) :
    ∑ n ∈ Ioc 0 N, n.divisors.card = ∑ d ∈ Ioc 0 N, N / d := by
  have h1 : ∀ n ∈ Ioc 0 N, n.divisors.card = ∑ d ∈ Ioc 0 N, if d ∣ n then 1 else 0 := by
    intro n hn
    rw [← Finset.card_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    have hn' := mem_Ioc.mp hn
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn'.1, le_trans (Nat.le_of_dvd hn'.1 hdn) hn'.2⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [← Finset.card_filter, Nat.Ioc_filter_dvd_card_eq_div]

lemma sum_div_le (N : ℕ) : ((∑ d ∈ Ioc 0 N, N / d : ℕ) : ℝ) ≤ N * (1 + Real.log N) := by
  have h1 : ((∑ d ∈ Ioc 0 N, N / d : ℕ) : ℝ) ≤ ∑ d ∈ Ioc 0 N, (N : ℝ) / d := by
    push_cast
    apply Finset.sum_le_sum
    intro d _
    exact Nat.cast_div_le
  have h2 : ∑ d ∈ Ioc 0 N, (N : ℝ) / d = N * (harmonic N : ℝ) := by
    rw [harmonic, Rat.cast_sum, Finset.mul_sum]
    have : Ioc 0 N = Ico 1 (N + 1) := by ext; simp; omega
    rw [this, Finset.range_eq_Ico, ← Finset.sum_Ico_add' (fun i : ℕ => (N : ℝ) / (i : ℝ)) 0 N 1]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h2] at h1
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (Nat.cast_nonneg N)

end ZA488750

open ZA488750 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx N
  have hN : N = ⌊x⌋₊ + 2 := rfl
  set M := ⌊x⌋₊ with hM
  have hMx : (M : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hNpos : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  -- termwise bound
  have hterm : ∀ p ∈ (range (M + 1)).filter Nat.Prime,
      (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt ((p : ℝ) + 2) * Real.log p ≤
        ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ) * (Real.sqrt N * Real.log x) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
    have hp2 : 2 ≤ p := hp'.2.two_le
    have h1 : Real.sqrt ((p : ℝ) + 2) ≤ Real.sqrt N := by
      apply Real.sqrt_le_sqrt
      rw [hN]; push_cast
      have : (p : ℝ) ≤ M := by exact_mod_cast hpM
      linarith
    have h2 : Real.log p ≤ Real.log x := by
      apply Real.log_le_log (by positivity)
      calc (p : ℝ) ≤ M := by exact_mod_cast hpM
        _ ≤ x := hMx
    have h3 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    push_cast
    have h4 : (0 : ℝ) ≤ 2 ^ (p + 2).primeFactors.card := by positivity
    calc (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt ((p : ℝ) + 2) * Real.log p
        ≤ (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt N * Real.log x := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 h4) h2 h3 (by positivity)
      _ = _ := by ring
  have hsum : ((∑ p ∈ (range (M + 1)).filter Nat.Prime, 2 ^ (p + 2).primeFactors.card : ℕ) : ℝ)
      ≤ N * (1 + Real.log N) := by
    have h1 : (∑ p ∈ (range (M + 1)).filter Nat.Prime, 2 ^ (p + 2).primeFactors.card) ≤
        ∑ n ∈ Ioc 0 N, n.divisors.card := by
      calc (∑ p ∈ (range (M + 1)).filter Nat.Prime, 2 ^ (p + 2).primeFactors.card)
          = ∑ n ∈ ((range (M + 1)).filter Nat.Prime).image (· + 2), 2 ^ n.primeFactors.card := by
            rw [Finset.sum_image]
            intro a _ b _ h
            simpa using h
        _ ≤ ∑ n ∈ Ioc 0 N, 2 ^ n.primeFactors.card := by
            apply Finset.sum_le_sum_of_subset
            intro n hn
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
            have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
            rw [Finset.mem_Ioc, hN]
            omega
        _ ≤ ∑ n ∈ Ioc 0 N, n.divisors.card := by
            apply Finset.sum_le_sum
            intro n hn
            exact two_pow_le_card_divisors n (by have := (Finset.mem_Ioc.mp hn).1; omega)
    have h2 := sum_card_divisors N
    have h3 := sum_div_le N
    calc _ ≤ ((∑ n ∈ Ioc 0 N, n.divisors.card : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := by rw [h2]; exact h3
  calc (∑ p ∈ (range (M + 1)).filter Nat.Prime,
        (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt ((p : ℝ) + 2) * Real.log p)
      ≤ ∑ p ∈ (range (M + 1)).filter Nat.Prime,
        ((2 ^ (p + 2).primeFactors.card : ℕ) : ℝ) * (Real.sqrt N * Real.log x) :=
        Finset.sum_le_sum hterm
    _ = ((∑ p ∈ (range (M + 1)).filter Nat.Prime, 2 ^ (p + 2).primeFactors.card : ℕ) : ℝ)
        * (Real.sqrt N * Real.log x) := by
        rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ (N * (1 + Real.log N)) * (Real.sqrt N * Real.log x) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
    _ = Real.sqrt N * Real.log x * N * (1 + Real.log N) := by ring
