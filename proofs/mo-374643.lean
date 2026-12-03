import OMAStatements.S_mo_374643

namespace ZetaAux
open OMA.S_mo_374643

lemma weight_pos {r : ℕ} (hr : 0 < r) (c : Composition r) : 0 < weight c := by
  unfold weight
  have hl : 0 < c.length := Composition.length_pos_of_pos c hr
  have hr' : (0 : ℚ) < r := by exact_mod_cast hr
  have hl' : (0 : ℚ) < c.length := by exact_mod_cast hl
  apply mul_pos
  · exact div_pos hr' hl'
  · apply List.prod_pos
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    positivity

lemma support_eq {r : ℕ} (hr : 0 < r) :
    (stieltjesPolynomial r).support = Finset.univ.image (fun c : Composition r => exponents c) := by
  have hr0 : r ≠ 0 := hr.ne'
  ext m
  simp only [stieltjesPolynomial, if_neg hr0, MvPolynomial.mem_support_iff,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine ⟨c, ?_⟩
    by_contra hne
    exact hc (if_neg hne)
  · rintro ⟨c, rfl⟩
    have hnn : ∀ d ∈ (Finset.univ : Finset (Composition r)),
        0 ≤ (if exponents d = exponents c then weight d else 0) := by
      intro d _
      split_ifs
      · exact (weight_pos hr d).le
      · exact le_refl _
    have := Finset.single_le_sum hnn (Finset.mem_univ c)
    rw [if_pos rfl] at this
    exact (lt_of_lt_of_le (weight_pos hr c) this).ne'

lemma card_eq (r : ℕ) :
    (Finset.univ.image (fun c : Composition r => exponents c)).card =
      Fintype.card (Nat.Partition r) := by
  symm
  rw [← Finset.card_univ]
  apply Finset.card_bij (fun π _ => (π.parts).toFinsupp)
  · intro π _
    rw [Finset.mem_image]
    refine ⟨⟨π.parts.toList, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
    · intro i hi
      exact π.parts_pos (Multiset.mem_toList.1 hi)
    · rw [← Multiset.sum_coe, Multiset.coe_toList]
      exact π.parts_sum
    · simp [exponents]
  · intro a _ b _ h
    exact Nat.Partition.ext (Multiset.toFinsupp.injective h)
  · intro m hm
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hm
    refine ⟨⟨(c.blocks : Multiset ℕ), fun hi => c.blocks_pos hi, ?_⟩, Finset.mem_univ _, rfl⟩
    rw [Multiset.sum_coe, c.blocks_sum]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_374643.main := by
  intro r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [OMA.S_mo_374643.stieltjesPolynomial, MvPolynomial.support_one, Fintype.card_unique]
  · rw [ZetaAux.support_eq hr, ZetaAux.card_eq]
