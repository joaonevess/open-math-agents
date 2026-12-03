import OMAStatements.S_mo_220857

theorem OMA.solution : type_of% @OMA.S_mo_220857.main := by
  intro n N K center p r R
  have hdisj : ∀ i j, Disjoint (Metric.closedBall (center i) (r : ℝ))
      (Metric.closedBall (center j) (r : ℝ)) ↔ 2 * (r : ℝ) < dist (center i) (center j) := by
    intro i j
    refine (disjoint_closedBall_closedBall_iff r.2 r.2).trans ?_
    rw [two_mul]
    exact Iff.rfl
  constructor
  · rintro ⟨T, hT, hpair, hsup⟩
    refine ⟨T, hT.ge, ?_, ?_⟩
    · intro i hi j hj hij hadj
      exact absurd hadj.2 (not_le.2 ((hdisj i j).1 (hpair hi hj hij)))
    · intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.le_sup (f := fun i => nndist (center i) p) hi).trans hsup⟩
  · rintro ⟨U, hK, hind, hsub⟩
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hK
    refine ⟨T, hTcard, ?_, ?_⟩
    · intro i hi j hj hij
      rw [hdisj]
      by_contra hle
      exact hind (hTU hi) (hTU hj) hij ⟨hij, not_lt.1 hle⟩
    · exact Finset.sup_le (fun i hi => (Finset.mem_filter.1 (hsub (hTU hi))).2)
