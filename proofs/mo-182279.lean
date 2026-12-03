import OMAStatements.S_mo_182279

theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  intro V _ _ _ Ω _ μ L h
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense V
  have h2 : ∀ᵐ t ∂μ, ∀ d ∈ D, L t d = 0 := by
    rw [MeasureTheory.ae_ball_iff hDc]
    intro d _
    exact h d
  filter_upwards [h2] with t ht v
  have hc1 : Continuous (fun v => L t v) := (L t).continuous
  have hc2 : Continuous (fun _ : V => (0 : ℝ)) := continuous_const
  exact congrFun (hc1.ext_on hDd hc2 (fun d hd => ht d hd)) v
