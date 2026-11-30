import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1
import Mathlib

open Filter Set ComplexConjugate
open scoped Topology

namespace A9Refl

lemma conj_Gammaℂ_ofReal (x : ℝ) : conj (Complex.Gammaℂ x) = Complex.Gammaℂ x := by
  rw [Complex.Gammaℂ_def]
  have h1 : (2 * (Real.pi : ℂ)) ^ (-(x : ℂ)) = (((2 * Real.pi) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
  rw [h1, Complex.Gamma_ofReal]
  simp [map_mul, Complex.conj_ofReal, map_ofNat]

lemma conj_LSeries_int (f : ℕ → ℤ) (x : ℝ) :
    conj (LSeries (fun n ↦ ((f n : ℤ) : ℂ)) x) = LSeries (fun n ↦ ((f n : ℤ) : ℂ)) x := by
  unfold LSeries
  rw [Complex.conj_tsum]
  congr 1
  funext n
  rw [LSeries.term_def]
  split_ifs with h
  · simp
  · have : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
    rw [this, map_div₀, Complex.conj_ofReal, map_intCast]

lemma key {F G L : ℂ → ℂ} {d n : ℕ}
    (hL : ∀ x : ℝ, 3/2 < x → conj (L x) = L x)
    (hF : AnalyticOnNhd ℂ F {s | 1/2 < s.re})
    (hFL : ∀ s : ℂ, 3/2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹)^d = L s)
    (hG : AnalyticAt ℂ G 1) (hG0 : G 1 ≠ 0)
    (hFG : F =ᶠ[𝓝 (1:ℂ)] fun z ↦ (z-1)^n * G z) : (logDeriv G 1).im = 0 := by
  set U : Set ℂ := {s | 1/2 < s.re} with hU
  have hUo : IsOpen U := Complex.isOpen_re_gt (1/2)
  let Fs : ℂ → ℂ := conj ∘ F ∘ conj
  have hFs : AnalyticOnNhd ℂ Fs U := by
    have : DifferentiableOn ℂ Fs U := by
      intro z hz
      have hz' : conj z ∈ U := by simpa [U] using hz
      have := (hF _ hz').differentiableAt.conj_conj
      simp only [Complex.conj_conj] at this
      exact this.differentiableWithinAt
    exact this.analyticOnNhd hUo
  have hreal : ∀ x : ℝ, 3/2 < x → Fs x = F x := by
    intro x hx
    have hx' : 3/2 < (x:ℂ).re := by simpa using hx
    have hpos : 0 < (x:ℂ).re := lt_trans (by norm_num) hx'
    have hQ : ((Complex.Gammaℂ x)⁻¹)^d ≠ 0 := by
      apply pow_ne_zero _ (inv_ne_zero ?_)
      rw [Complex.Gammaℂ_def]
      have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.cpow_ne_zero_iff.mpr (.inl hπ)))
        (Complex.Gamma_ne_zero_of_re_pos hpos)
    have hQc : conj (((Complex.Gammaℂ x)⁻¹)^d) = ((Complex.Gammaℂ x)⁻¹)^d := by
      rw [map_pow, map_inv₀, conj_Gammaℂ_ofReal]
    have h1 := hFL x hx'
    have h2 : conj (F x) * conj (((Complex.Gammaℂ x)⁻¹)^d) = conj (L x) := by
      rw [← map_mul, h1]
    rw [hQc, hL x hx, ← h1] at h2
    simp only [Fs, Function.comp, Complex.conj_ofReal]
    exact mul_right_cancel₀ hQ h2
  have hfreq : ∃ᶠ z in 𝓝[≠] (2:ℂ), Fs z = F z := by
    let u : ℕ → ℂ := fun k ↦ ((2 + 1 / ((k:ℝ) + 1) : ℝ) : ℂ)
    have hu : Tendsto u atTop (𝓝[≠] (2:ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2
        have h1 := (Complex.continuous_ofReal.tendsto _).comp h0
        simpa [u, Function.comp_def] using h1
      · refine Eventually.of_forall fun k ↦ ?_
        intro h
        have h2 : ((2 + 1 / ((k:ℝ) + 1) : ℝ) : ℂ) = ((2:ℝ):ℂ) := by
          rw [Set.mem_singleton_iff] at h; exact h.trans (by norm_num)
        have h3 := Complex.ofReal_injective h2
        have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
        linarith
    apply hu.frequently
    refine Eventually.frequently (Eventually.of_forall fun k ↦ ?_)
    apply hreal
    have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
    linarith
  have heq : EqOn Fs F U := hFs.eqOn_of_preconnected_of_frequently_eq hF
    (convex_halfSpace_re_gt _).isPreconnected (by simp [U]; norm_num) hfreq
  have hnear : ∀ᶠ z in 𝓝 (1:ℂ), Fs z = F z :=
    Filter.mem_of_superset (hUo.mem_nhds (by simp [U]; norm_num)) fun z hz ↦ heq hz
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (1:ℂ)) (𝓝 (1:ℂ)) := by
    have := Complex.continuous_conj.tendsto (1:ℂ)
    simpa using this
  let Gs : ℂ → ℂ := conj ∘ G ∘ conj
  have hpunct : ∀ᶠ z in 𝓝[≠] (1:ℂ), Gs z = G z := by
    have hA : ∀ᶠ z in 𝓝 (1:ℂ), Fs z = (z-1)^n * Gs z := by
      filter_upwards [hconj.eventually hFG] with z hz
      simp only [Fs, Gs, Function.comp, hz, map_mul, map_pow, map_sub, Complex.conj_conj,
        map_one]
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hA, hnear, hFG] with z h1 h2 h3 hz
    have hz' : (z-1)^n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    exact mul_left_cancel₀ hz' (h1.symm.trans (h2.trans h3))
  have hGc : ContinuousAt G 1 := hG.continuousAt
  have hGsc : ContinuousAt Gs 1 := by
    have : ContinuousAt (G ∘ conj) 1 := by
      apply ContinuousAt.comp (by simpa using hGc) Complex.continuous_conj.continuousAt
    exact Complex.continuous_conj.continuousAt.comp this
  have h1eq : Gs 1 = G 1 := by
    have t1 : Tendsto Gs (𝓝[≠] (1:ℂ)) (𝓝 (Gs 1)) := hGsc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto G (𝓝[≠] (1:ℂ)) (𝓝 (G 1)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (t1.congr' hpunct) t2
  have hev : Gs =ᶠ[𝓝 (1:ℂ)] G := by
    have := eventually_nhdsWithin_iff.mp hpunct
    filter_upwards [this] with z hz
    by_cases h : z = 1
    · rw [h]; exact h1eq
    · exact hz h
  have hd : deriv Gs 1 = deriv G 1 := hev.deriv_eq
  have hd' : deriv Gs 1 = conj (deriv G 1) := by
    simp only [Gs, deriv_conj_conj, Function.comp, map_one]
  have hv : conj (G 1) = G 1 := by
    simpa [Gs] using h1eq
  rw [← Complex.conj_eq_iff_im, logDeriv_apply, map_div₀, hv, ← hd', hd]

end A9Refl

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro K _ _ _ E _ F G n hF hFL hG hG0 hFG
  refine A9Refl.key (L := E.LSeries) (d := Module.finrank ℚ K) ?_ hF hFL hG hG0 hFG
  intro x _
  exact A9Refl.conj_LSeries_int (fun m ↦ (WeierstrassCurve.LFunction E) m) x
