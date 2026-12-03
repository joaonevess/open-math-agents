import OMAStatements.S_mo_203006

open MeasureTheory
open OMA.S_mo_203006

theorem OMA.solution : type_of% @OMA.S_mo_203006.main := by
  constructor
  · intro n m hmn μ hμ f g hf hg
    have hfm : Measurable f := hf.continuous.measurable
    have hgm : Measurable g := hg.continuous.measurable
    have hfg : Measurable (fun x => (f x, g x)) := hfm.prodMk hgm
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hfg]; rfl
    · rw [Measure.map_map measurable_snd hfg]; rfl
    · rw [Measure.map_map (show Measurable (fun z : Coordinates m × Coordinates m => z.1 + z.2) from measurable_fst.add measurable_snd) hfg]; rfl
  · let a : Coordinates 2 := ![0, 0]
    let b : Coordinates 2 := ![1, 0]
    let μ : Measure (Coordinates 2) :=
      (2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b
    have m0 : Measurable (fun x : Coordinates 2 => x 0) := measurable_pi_apply 0
    have m1 : Measurable (fun x : Coordinates 2 => 1 - x 0) := measurable_const.sub m0
    have m2 : Measurable (fun x : Coordinates 2 => x 0 + x 0) := m0.add m0
    have m3 : Measurable (fun x : Coordinates 2 => x 0 + (1 - x 0)) := m0.add m1
    refine ⟨μ, fun x => x 0, fun x => x 0, fun x => 1 - x 0, ?_, contDiff_apply ℝ ℝ 0,
      contDiff_apply ℝ ℝ 0, contDiff_const.sub (contDiff_apply ℝ ℝ 0), ?_, ?_⟩
    · constructor
      simp [μ, ENNReal.inv_two_add_inv_two]
    · simp only [μ, Measure.map_add _ _ m0, Measure.map_add _ _ m1, Measure.map_smul,
        Measure.map_dirac' m0, Measure.map_dirac' m1, a, b]
      simp [add_comm]
    · simp only [μ, Measure.map_add _ _ m2, Measure.map_add _ _ m3, Measure.map_smul,
        Measure.map_dirac' m2, Measure.map_dirac' m3, a, b]
      intro h
      have := congrArg (fun ν : Measure ℝ => ν {0}) h
      simp [Measure.dirac_apply'] at this
