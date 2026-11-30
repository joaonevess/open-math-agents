import OMAReductions.R_Erdos1052_erdos_1052_R42

namespace A9E1052R42
open OMA.R_Erdos1052_erdos_1052_R42 Finset

lemma card_udiv {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter (fun d => Nat.Coprime d (n / d))).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

lemma sum_sq_udiv {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d ^ 2 =
      ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) := by
  have e : ∀ p, p ^ (2 * n.factorization p) = (p ^ n.factorization p) ^ 2 := fun p => by
    rw [← pow_mul, mul_comm]
  simp_rw [e]
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => by rw [Finset.prod_pow, ← eq_ppart_of_mem_udiv hd])

lemma step_ineq (M : ℝ) (hM : 0 ≤ M) :
    (1 + 1 / (M + 3) ^ 2) * (3 / 2 * (M + 2) / (M + 3)) ≤ 3 / 2 * (M + 1 + 2) / (M + 1 + 3) := by
  have e : (1 + 1 / (M + 3) ^ 2) * (3 / 2 * (M + 2) / (M + 3)) =
      3 / 2 * (((M + 3) ^ 2 + 1) * (M + 2)) / (M + 3) ^ 3 := by
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg M, sq_nonneg (M + 3), mul_nonneg hM (sq_nonneg M)]

lemma odd_prod_bound (M : ℕ) :
    ∏ m ∈ (range (M + 3)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m), (1 + 1 / (m : ℝ) ^ 2) ≤
      3 / 2 * ((M : ℝ) + 2) / ((M : ℝ) + 3) := by
  induction M with
  | zero =>
    rw [show (range (0 + 3)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m) = ∅ by
      ext m; simp <;> omega]
    norm_num
  | succ M ih =>
    rw [show M + 1 + 3 = (M + 3) + 1 by ring, Finset.range_add_one, Finset.filter_insert]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hstep : 3 / 2 * ((M : ℝ) + 2) / ((M : ℝ) + 3) ≤
        3 / 2 * (((M + 1 : ℕ) : ℝ) + 2) / (((M + 1 : ℕ) : ℝ) + 3) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    split_ifs with hP
    · rw [Finset.prod_insert (by simp)]
      have h0 := mul_le_mul_of_nonneg_left ih
        (show (0 : ℝ) ≤ 1 + 1 / ((M + 3 : ℕ) : ℝ) ^ 2 by positivity)
      push_cast at h0 ⊢
      exact h0.trans (step_ineq _ hM)
    · exact ih.trans hstep

lemma odd_prod_le (S : Finset ℕ) (hS : ∀ p ∈ S, p % 2 = 1 ∧ 3 ≤ p) :
    ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2) ≤ 3 / 2 := by
  set M := S.sup id
  have hsub : S ⊆ (range (M + 3)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hS p hp⟩
    have : p ≤ M := Finset.le_sup (f := id) hp
    omega
  calc ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2)
      = ∏ m ∈ (range (M + 3)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m),
          (if m ∈ S then (1 + 1 / (m : ℝ) ^ 2) else 1) := by
        rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hsub]
    _ ≤ ∏ m ∈ (range (M + 3)).filter (fun m => m % 2 = 1 ∧ 3 ≤ m), (1 + 1 / (m : ℝ) ^ 2) := by
        apply Finset.prod_le_prod
        · intro m _
          split_ifs <;> positivity
        · intro m _
          split_ifs
          · exact le_rfl
          · have : (0 : ℝ) ≤ 1 / (m : ℝ) ^ 2 := by positivity
            linarith
    _ ≤ 3 / 2 * ((M : ℝ) + 2) / ((M : ℝ) + 3) := odd_prod_bound M
    _ ≤ 3 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

lemma lemmaA (S : Finset ℕ) (hS : ∀ p ∈ S, p % 2 = 1 ∧ 3 ≤ p) (e : ℕ → ℕ)
    (he : ∀ p ∈ S, 1 ≤ e p) :
    2 * ∏ p ∈ S, (1 + p ^ (2 * e p)) ≤ 3 * ∏ p ∈ S, p ^ (2 * e p) := by
  have key : 2 * ∏ p ∈ S, (1 + (p : ℝ) ^ (2 * e p)) ≤ 3 * ∏ p ∈ S, (p : ℝ) ^ (2 * e p) := by
    have hsplit : ∏ p ∈ S, (1 + (p : ℝ) ^ (2 * e p)) =
        (∏ p ∈ S, (p : ℝ) ^ (2 * e p)) * ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ (2 * e p)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ (2 * e p) := by
        have := (hS p hp).2
        positivity
      field_simp
      ring
    have hq : ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ (2 * e p)) ≤ ∏ p ∈ S, (1 + 1 / (p : ℝ) ^ 2) := by
      apply Finset.prod_le_prod
      · intro p hp; positivity
      · intro p hp
        have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hS p hp).2
        have hle : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * e p) :=
          pow_le_pow_right₀ (by linarith) (by have := he p hp; omega)
        have : 1 / (p : ℝ) ^ (2 * e p) ≤ 1 / (p : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hle
        linarith
    have hpos : (0 : ℝ) ≤ ∏ p ∈ S, (p : ℝ) ^ (2 * e p) := Finset.prod_nonneg (fun p _ => by positivity)
    rw [hsplit]
    have := (hq.trans (odd_prod_le S hS))
    nlinarith
  exact_mod_cast key

lemma bound3 {n : ℕ} (hn : n ≠ 0) (h4 : 4 ≤ n.factorization 2) :
    512 * ∏ p ∈ n.primeFactors, (1 + p ^ (2 * n.factorization p)) ≤ 771 * n ^ 2 := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hn2 : n ^ 2 = ∏ p ∈ n.primeFactors, p ^ (2 * n.factorization p) := by
    conv_lhs => rw [← prod_primeFactors_pow_self hn]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, mul_comm]
  rw [hn2, ← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h2]
  have hS : ∀ p ∈ n.primeFactors.erase 2, p % 2 = 1 ∧ 3 ≤ p := by
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.2
    rcases hpp.eq_two_or_odd with h | h
    · exact absurd h hp.1
    · exact ⟨h, by have := hpp.two_le; omega⟩
  have he : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ n.factorization p := by
    intro p hp
    rw [Finset.mem_erase] at hp
    have hpp := Nat.prime_of_mem_primeFactors hp.2
    exact (hpp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp.2)
  have hA := lemmaA (n.primeFactors.erase 2) hS (fun p => n.factorization p) he
  generalize ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ (2 * n.factorization p)) = X at hA ⊢
  generalize ∏ p ∈ n.primeFactors.erase 2, p ^ (2 * n.factorization p) = Y at hA ⊢
  have hF : 256 ≤ 2 ^ (2 * n.factorization 2) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (2 * n.factorization 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  generalize 2 ^ (2 * n.factorization 2) = F at hF ⊢
  nlinarith [Nat.mul_le_mul_left (256 * (1 + F)) hA, Nat.mul_le_mul_right Y hF]

end A9E1052R42

open A9E1052R42 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R42.H1 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.ne'
  refine ⟨card_udiv hn0, sum_sq_udiv hn0, fun h4 _ => ?_, fun hsum => ?_⟩
  · rw [sum_sq_udiv hn0]
    exact bound3 hn0 h4
  · have hcs : (∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d) ^ 2 ≤
        (n.divisors.filter (fun d => Nat.Coprime d (n / d))).card *
          ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [hsum, card_udiv hn0] at hcs
    nlinarith
