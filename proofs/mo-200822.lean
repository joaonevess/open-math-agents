import OMAStatements.S_mo_200822

open OMA.S_mo_200822

theorem OMA.solution : type_of% @OMA.S_mo_200822.main := by
  intro m n q hn d h p
  have hp : p = (((colorings m n q).filter (agrees d h)).card : ENNReal) /
      ((colorings m n q).card : ENNReal) := by
    have := PMF.toOuterMeasure_uniformOfFinset_apply hn {c | agrees d h c}
    classical
    convert this using 3
    apply congrArg
    ext x
    simp
  refine ⟨hp, ?_⟩
  rw [hp, ENNReal.div_pos_iff]
  have hne : ((colorings m n q).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall,
    not_not, hne, not_false_eq_true, and_true]
  constructor
  · rintro ⟨c, hc, hca⟩
    exact ⟨c, (by simpa [colorings] using hc), hca⟩
  · rintro ⟨c, hc, hca⟩
    exact ⟨c, by simpa [colorings] using hc, hca⟩
