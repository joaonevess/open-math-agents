import OMAStatements.S_mo_304453

namespace ZetaAux

open MeasureTheory OMA.S_mo_304453
open scoped ENNReal

lemma dom_trans {X : Type*} [MeasurableSpace X] {a b c : Measure X}
    (h1 : Dominated a b) (h2 : Dominated b c) : Dominated a c := by
  obtain ⟨C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  refine ⟨C₁ * C₂, ?_⟩
  rw [Measure.le_iff'] at *
  intro s
  have e1 := h1 s
  have e2 := h2 s
  simp only [Measure.smul_apply, smul_eq_mul] at e1 e2 ⊢
  calc a s ≤ C₁ * b s := e1
    _ ≤ C₁ * (C₂ * c s) := by gcongr
    _ = ((C₁ * C₂ : NNReal) : ℝ≥0∞) * c s := by push_cast; ring

lemma dom_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) {a b : Measure X} (h : Dominated a b) :
    Dominated (a.map f) (b.map f) := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.map_apply hf hs, Measure.smul_apply, Measure.map_apply hf hs, smul_eq_mul]
  have := h (f ⁻¹' s)
  simpa using this

lemma bd_iff {Y : Type*} [MeasurableSpace Y] {l ν : Measure Y} [SigmaFinite l] [SigmaFinite ν]
    (hac : ν ≪ l) : BoundedDerivative ν l ↔ Dominated ν l := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    calc ν = l.withDensity (ν.rnDeriv l) := (Measure.withDensity_rnDeriv_eq ν l hac).symm
      _ ≤ l.withDensity (fun _ => (C : ℝ≥0∞)) := withDensity_mono hC
      _ = (C : ℝ≥0∞) • l := withDensity_const _
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν l)
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    have := hC s
    simpa [mul_comm] using this

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' h1 h2 h3 h4
  have hA := ZetaAux.bd_iff hν
  have hA' := ZetaAux.bd_iff hν'
  refine ⟨hA, ?_⟩
  rw [hA, hA']
  constructor
  · intro h
    exact ZetaAux.dom_trans h4 (ZetaAux.dom_trans h (ZetaAux.dom_map hf h1))
  · intro h
    exact ZetaAux.dom_trans h3 (ZetaAux.dom_trans h (ZetaAux.dom_map hf h2))
