import OMAStatements.S_mo_357546

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_357546.main := by
  intro Ω _ P _ X Y hY s hs hX
  have hle : (⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) inferInstance) ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun τ _ => (hY τ).comap_le
  have hle2 : MeasurableSpace.comap (Y s) (inferInstance : MeasurableSpace ℝ) ≤
      ⨆ τ ∈ Set.Icc (0 : ℝ) s, MeasurableSpace.comap (Y τ) (inferInstance : MeasurableSpace ℝ) :=
    le_iSup₂_of_le s ⟨hs.le, le_rfl⟩ le_rfl
  exact (condExp_condExp_of_le hle2 hle).symm
