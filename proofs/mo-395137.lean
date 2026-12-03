import OMAStatements.S_mo_395137

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hterm _hbd hc1 hc2 hpos hpde
  set φ : ℝ → ℝ := fun t => -deriv (fun x => deriv (fun y => u t y) x) 0 with hφ
  have hφc : Continuous φ := hc2.neg
  have hφ1 : φ 1 = 0 := by
    have h0 : (fun x => deriv (fun y => u 1 y) x) =ᶠ[nhds (0 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
      have h00 : (fun y => u 1 y) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hterm y hy
      simpa using h00.deriv_eq
    simp only [hφ]
    rw [h0.deriv_eq]
    simp
  have hlim : Filter.Tendsto φ (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have := hφc.tendsto 1
      rw [hφ1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hpos t ht 0 ⟨by norm_num, by norm_num⟩
  have hlog : Filter.Tendsto (fun t => Real.log (φ t)) (nhdsWithin 1 (Set.Iio 1)) Filter.atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hlim
  have hg : Filter.Tendsto (fun t => 2 * deriv (fun s => u s 0) t) (nhdsWithin 1 (Set.Iio 1))
      (nhds (2 * deriv (fun s => u s 0) 1)) :=
    ((hc1.tendsto 1).const_mul 2).mono_left nhdsWithin_le_nhds
  have heq : (fun t => 2 * deriv (fun s => u s 0) t) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      fun t => Real.log (φ t) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hpde t ht 0 ⟨by norm_num, by norm_num⟩
  exact not_tendsto_nhds_of_tendsto_atBot (hlog.congr' heq.symm) _ hg
