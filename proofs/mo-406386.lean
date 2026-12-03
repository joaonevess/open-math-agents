import OMAStatements.S_mo_406386

theorem OMA.solution : type_of% @OMA.S_mo_406386.main := by
  intro R _ n m f
  constructor
  · intro h i
    have h1 := h ∅ {i}
    have h2 : OMA.S_mo_406386.koszulEntry f ∅ {i} = f i := by
      have : ({i} : Finset (Fin n)).filter (· < i) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]; omega
      simp [OMA.S_mo_406386.koszulEntry, this]
    rw [h2] at h1
    exact (Ideal.Quotient.eq_zero_iff_mem).1 h1
  · intro h t s
    rw [Ideal.Quotient.eq_zero_iff_mem]
    unfold OMA.S_mo_406386.koszulEntry
    refine Ideal.sum_mem _ fun i _ => ?_
    split_ifs
    · exact Ideal.mul_mem_left _ _ (h i)
    · exact m.zero_mem
