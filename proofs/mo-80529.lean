import OMAStatements.S_mo_80529

namespace ZetaAux

open Filter Topology

theorem tend_pos : Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa only [Complex.ofReal_zero, Function.comp_def] using this
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp [ht.ne']

theorem tend_neg : Tendsto (fun t : ℝ => ((-t⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h0 : Tendsto (fun t : ℝ => -t⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    have := (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa only [Complex.ofReal_zero, Function.comp_def] using this
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simp [ht.ne']

theorem not_mero (c : ℂ) (hc : c ≠ 0) :
    ¬ MeromorphicAt (fun z : ℂ => c * Complex.exp z⁻¹) 0 := by
  intro hm
  have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc
  rcases lt_or_ge (meromorphicOrderAt (fun z : ℂ => c * Complex.exp z⁻¹) 0) 0 with ho | ho
  · have h1 := (tendsto_cobounded_of_meromorphicOrderAt_neg ho).comp tend_neg
    have h3 := tendsto_norm_cobounded_atTop.comp h1
    have h2 : Tendsto (fun t : ℝ => ‖c * Complex.exp (((-t⁻¹ : ℝ) : ℂ))⁻¹‖) atTop (𝓝 0) := by
      have e : ∀ t : ℝ, ‖c * Complex.exp (((-t⁻¹ : ℝ) : ℂ))⁻¹‖ = ‖c‖ * Real.exp (-t) := by
        intro t
        rcases eq_or_ne t 0 with rfl | ht
        · simp
        · rw [norm_mul, Complex.norm_exp]
          congr 2
          simp [ht]
      simp only [e]
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul ‖c‖
      simpa using h
    exact not_tendsto_atTop_of_tendsto_nhds h2 h3
  · obtain ⟨c', hc'⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho
    have h1 := hc'.comp tend_pos
    have h2 := h1.norm
    have h3 : Tendsto (fun t : ℝ => ‖c * Complex.exp (((t⁻¹ : ℝ) : ℂ))⁻¹‖) atTop atTop := by
      have e : ∀ t : ℝ, 0 < t → ‖c * Complex.exp (((t⁻¹ : ℝ) : ℂ))⁻¹‖ = ‖c‖ * Real.exp t := by
        intro t ht
        rw [norm_mul, Complex.norm_exp]
        congr 2
        simp [ht.ne']
      refine Tendsto.congr' ?_ ((Real.tendsto_exp_atTop).const_mul_atTop hcn)
      filter_upwards [eventually_gt_atTop 0] with t ht
      exact (e t ht).symm
    exact not_tendsto_atTop_of_tendsto_nhds h2 h3

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  refine ⟨fun z => Complex.exp z⁻¹, fun z => 2 * Complex.exp z⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have ha : AnalyticAt ℂ (fun z : ℂ => Complex.exp z⁻¹) z := (analyticAt_inv hz).cexp
    exact ⟨ha, analyticAt_const.mul ha, Complex.exp_ne_zero _, by simp [Complex.exp_ne_zero]⟩
  · simpa using ZetaAux.not_mero 1 one_ne_zero
  · exact ZetaAux.not_mero 2 two_ne_zero
  · intro h
    have : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, False := by
      filter_upwards [h] with z hz
      exact Complex.exp_ne_zero z⁻¹ (by linear_combination -hz)
    obtain ⟨z, hz⟩ := this.exists
    exact hz
  · intro n r hr
    have hl : logDeriv (fun z : ℂ => Complex.exp z⁻¹) =
        logDeriv (fun z : ℂ => 2 * Complex.exp z⁻¹) := by
      funext z
      rw [logDeriv_apply, logDeriv_apply, deriv_const_mul_field', mul_div_mul_left _ _ two_ne_zero]
    unfold OMA.S_mo_80529.moment
    rw [hl]
