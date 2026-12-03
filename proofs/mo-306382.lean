import OMAStatements.S_mo_306382

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_306382.main := by
  intro v hv hv0 U hU h0U hchar _hker
  have hA : ((fderiv ℝ v 0).toLinearMap) ^ 2 = 0 := by
    have := LinearMap.aeval_self_charpoly (fderiv ℝ v 0).toLinearMap
    rw [hchar] at this
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Module.End.genEigenspace_nat]
    simp [hA]
  · have hc : ContDiffAt ℝ 1 v 0 := hv.contDiffAt
    obtain ⟨r, hr, ε, hε, H⟩ :=
      hc.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨U ∩ Metric.ball 0 r, hU.inter Metric.isOpen_ball,
      ⟨h0U, Metric.mem_ball_self hr⟩, Set.inter_subset_left, ?_⟩
    intro x hx
    obtain ⟨γ, hγ0, hγ⟩ := H x (Metric.ball_subset_closedBall hx.2)
    refine ⟨γ, hγ0, ?_⟩
    have hIoo : Set.Ioo (0 - ε) (0 + ε) ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
    have hcont : ContinuousAt γ 0 := (hγ 0 ⟨by linarith, by linarith⟩).continuousAt
    have hW : U ∩ Metric.ball 0 r ∈ nhds (γ 0) := by
      rw [hγ0]; exact (hU.inter Metric.isOpen_ball).mem_nhds hx
    filter_upwards [hIoo, hcont.eventually_mem hW] with t ht hmem
    exact ⟨hmem, hγ t ht⟩
