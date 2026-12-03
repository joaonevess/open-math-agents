import OMAStatements.S_mo_194991

open MeasureTheory
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  refine ⟨?_, ?_⟩
  · intro Ω m d 𝓕 f hcont
    constructor
    · intro h X hX i
      let mα : MeasurableSpace (↥(Set.Iic i) × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
      have key := measurable_uncurry_of_continuous_of_measurable
        (α := ↥(Set.Iic i) × Ω) (ι := Fin d → ℝ) (β := ℝ)
        (u := fun (x : Fin d → ℝ) (p : ↥(Set.Iic i) × Ω) => f x p.1 p.2)
        (fun p => hcont p.1 p.2) (fun x => h x i)
      exact key.comp ((hX i).prodMk measurable_id)
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const 𝓕 x)
  · refine ⟨⟨fun _ => ⊥, fun _ _ _ => le_rfl, fun _ => bot_le⟩,
      fun _ _ ω => if ω then 1 else 0, fun _ _ => 0, ?_, ?_, ?_⟩
    · intro t ω
      exact continuous_const
    · exact isProgressive_const _ _
    · intro h
      have hA := h.adapted 0
      have hm : MeasurableSet[(⊥ : MeasurableSpace Bool)] ((fun ω : Bool => if ω then (1:ℝ) else 0) ⁻¹' {1}) :=
        hA (measurableSet_singleton 1)
      rw [MeasurableSpace.measurableSet_bot_iff] at hm
      rcases hm with hm | hm
      · have : true ∈ ((fun ω : Bool => if ω then (1:ℝ) else 0) ⁻¹' {1}) := by simp
        rw [hm] at this; exact this
      · have : false ∈ ((fun ω : Bool => if ω then (1:ℝ) else 0) ⁻¹' {1}) := by rw [hm]; trivial
        simp at this
