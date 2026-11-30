import OMAReductions.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1

namespace A9Erdos647Div

theorem card_divisors_le (m B : ℕ) :
    m.divisors.card ≤ (∏ p ∈ m.primeFactors.filter (· ≤ B), (m.factorization p + 1)) *
      2 ^ (∑ p ∈ m.primeFactors.filter (B < ·), m.factorization p) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  rw [Nat.card_divisors hm.ne', ← Finset.prod_filter_mul_prod_filter_not m.primeFactors (· ≤ B)]
  gcongr
  have hf : m.primeFactors.filter (fun p => ¬ p ≤ B) = m.primeFactors.filter (B < ·) := by
    apply Finset.filter_congr
    intro x _
    simp
  rw [hf, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' 
  intro i _
  exact Nat.lt_two_pow_self

end A9Erdos647Div

theorem OMA.solution : OMA.R_Erdos647_erdos_647_variants_infinite_R1_H1_R1.H1 := by
  intro h K
  obtain ⟨t, hKt, hp, hj⟩ := h K
  refine ⟨t, hKt, hp, ?_⟩
  intro j hj0 hjK hjn
  obtain ⟨B, hB⟩ := hj j hj0 hjK hjn
  exact (A9Erdos647Div.card_divisors_le _ B).trans hB
