import OMAStatements.S_mo_179591

open OMA.S_mo_179591

theorem OMA.solution : type_of% @OMA.S_mo_179591.main := by
  intro E M _ _ _ _ _ _ _ p ε _ hc r hr
  have h1 : TotallyBounded (closure (neighborhood (E := E) p ε)) := hc.totallyBounded
  have h2 : TotallyBounded (neighborhood (E := E) p ε) := h1.subset subset_closure
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded h2 r hr
  exact ⟨t, htf, hts, hcov⟩
