import OMAStatements.S_mo_381854

namespace ZetaAux

open MeasureTheory ProbabilityTheory Filter Topology

noncomputable def Z (t : Fin 1 → ℝ) (ω : ℝ) : ℝ := if ω = t 0 then 1 else 0

theorem Z_meas (t : Fin 1 → ℝ) : Measurable (Z t) := by
  unfold Z
  exact measurable_const.ite (measurableSet_singleton _) measurable_const

theorem Z_ae (t : Fin 1 → ℝ) : Z t =ᵐ[gaussianReal 0 1] fun _ => 0 := by
  have h : gaussianReal 0 1 {t 0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with ω hω
  have : ω ≠ t 0 := hω
  simp [Z, this]

theorem Z_gauss : IsGaussianProcess Z (gaussianReal 0 1) := by
  refine ⟨fun I => ⟨?_⟩⟩
  have h1 : ∀ᵐ ω ∂(gaussianReal 0 1), ∀ t ∈ I, Z t ω = 0 :=
    Filter.eventually_all_finset I |>.2 (fun t _ => Z_ae t)
  have h2 : (fun ω => I.restrict (fun t => Z t ω)) =ᵐ[gaussianReal 0 1] fun _ => (0 : I → ℝ) := by
    filter_upwards [h1] with ω hω
    funext t
    exact hω t t.2
  rw [Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]
  infer_instance

end ZetaAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_381854.main) := by
  intro h
  have key := h 1 ℝ (ProbabilityTheory.gaussianReal 0 1) ZetaAux.Z ZetaAux.Z_meas ZetaAux.Z_gauss
  have hR : ∃ Y : (Fin 1 → ℝ) → ℝ → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t, ZetaAux.Z t =ᵐ[ProbabilityTheory.gaussianReal 0 1] Y t) ∧
      ∀ᵐ ω ∂(ProbabilityTheory.gaussianReal 0 1), Continuous (fun t => Y t ω) :=
    ⟨fun _ _ => 0, fun _ => measurable_const, fun t => ZetaAux.Z_ae t,
      MeasureTheory.ae_of_all _ (fun _ => continuous_const)⟩
  have hL := key.2 hR
  obtain ⟨ω, hω⟩ := hL.exists
  have hc : Continuous (fun s : ℝ => ZetaAux.Z (fun _ => ω + s) ω) :=
    hω.comp (continuous_pi (fun _ => continuous_const.add continuous_id))
  have hf0 : ZetaAux.Z (fun _ => ω + 0) ω = 1 := by simp [ZetaAux.Z]
  have hf : ∀ s : ℝ, s ≠ 0 → ZetaAux.Z (fun _ => ω + s) ω = 0 := by
    intro s hs
    simp [ZetaAux.Z, hs]
  have t1 : Filter.Tendsto (fun s : ℝ => ZetaAux.Z (fun _ => ω + s) ω) (nhdsWithin 0 {0}ᶜ)
      (nhds 1) := by
    rw [← hf0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have t2 : Filter.Tendsto (fun s : ℝ => ZetaAux.Z (fun _ => ω + s) ω) (nhdsWithin 0 {0}ᶜ)
      (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hf s hs).symm
  have := tendsto_nhds_unique t1 t2
  norm_num at this
