import OMAStatements.S_mo_413331
import Mathlib

universe u

namespace ZetaAux

lemma ext {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (W : Submodule ℂ A) (a : A) (z : ℂ)
    (hz : ∀ w ∈ W, ∀ c d : ℂ, ‖c + d * z‖ ≤ ‖w + c • (1 : A) + d • a‖) :
    ∃ f : A →L[ℂ] ℂ, f 1 = 1 ∧ ‖f‖ ≤ 1 ∧ (∀ w ∈ W, f w = 0) ∧ f a = z := by
  classical
  let φ : W × (ℂ × ℂ) →ₗ[ℂ] A := W.subtype.coprod
    ((LinearMap.toSpanSingleton ℂ A 1).coprod (LinearMap.toSpanSingleton ℂ A a))
  let ψ : W × (ℂ × ℂ) →ₗ[ℂ] ℂ := (0 : W →ₗ[ℂ] ℂ).coprod
    ((LinearMap.id).coprod (LinearMap.toSpanSingleton ℂ ℂ z))
  have hφ : ∀ x : W × (ℂ × ℂ), φ x = (x.1 : A) + x.2.1 • (1 : A) + x.2.2 • a := by
    intro x; simp [φ, add_assoc]
  have hψ : ∀ x : W × (ℂ × ℂ), ψ x = x.2.1 + x.2.2 * z := by
    intro x; simp [ψ]
  have hb : ∀ x, ‖ψ x‖ ≤ ‖φ x‖ := by
    intro x; rw [hφ, hψ]; exact hz _ x.1.2 _ _
  have hker : LinearMap.ker φ ≤ LinearMap.ker ψ := by
    intro x hx
    have h := hb x
    rw [LinearMap.mem_ker.1 hx, norm_zero] at h
    exact LinearMap.mem_ker.2 (norm_le_zero_iff.1 h)
  let g : LinearMap.range φ →ₗ[ℂ] ℂ :=
    (Submodule.liftQ (LinearMap.ker φ) ψ hker).comp φ.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ x, g ⟨φ x, LinearMap.mem_range_self φ x⟩ = ψ x := by
    intro x
    simp [g, LinearMap.quotKerEquivRange_symm_apply_image]
  let g' : LinearMap.range φ →L[ℂ] ℂ := LinearMap.mkContinuous g 1 (by
    rintro ⟨y, x, rfl⟩
    rw [hg x, one_mul]
    exact hb x)
  have hg'n : ‖g'‖ ≤ 1 := LinearMap.mkContinuous_norm_le g zero_le_one _
  obtain ⟨F, hF, hFn⟩ := exists_extension_norm_eq (LinearMap.range φ) g'
  have hFx : ∀ x, F (φ x) = ψ x := by
    intro x
    have := hF ⟨φ x, LinearMap.mem_range_self φ x⟩
    simpa [g', hg] using this
  refine ⟨F, ?_, hFn ▸ hg'n, ?_, ?_⟩
  · have := hFx (0, (1, 0))
    rw [hφ, hψ] at this
    simpa using this
  · intro w hw
    have := hFx (⟨w, hw⟩, (0, 0))
    rw [hφ, hψ] at this
    simpa using this
  · have := hFx (0, (0, 1))
    rw [hφ, hψ] at this
    simpa using this

end ZetaAux

open OMA.S_mo_413331 in
theorem OMA.solution : type_of% @OMA.S_mo_413331.main := by
  intro A _ W _
  have hadm : ∀ f : A →L[ℂ] ℂ, StateVanishing W f → ∀ a, AdmissibleValue W a (f a) := by
    rintro f ⟨hf1, hfn, hfW⟩ a w hw c d
    have h : c + d * f a = f (w + c • (1 : A) + d • a) := by
      simp [hfW w hw, hf1]
    rw [h]
    calc ‖f (w + c • (1 : A) + d • a)‖ ≤ ‖f‖ * ‖w + c • (1 : A) + d • a‖ := f.le_opNorm _
      _ ≤ 1 * ‖w + c • (1 : A) + d • a‖ := by gcongr
      _ = _ := one_mul _
  have hext : ∀ a z, AdmissibleValue W a z → ∃ f, StateVanishing W f ∧ f a = z := by
    intro a z hz
    obtain ⟨f, h1, hn, hW, ha⟩ := ZetaAux.ext W a z hz
    exact ⟨f, ⟨h1, hn, hW⟩, ha⟩
  have hex : (∃ f : A →L[ℂ] ℂ, StateVanishing W f) ↔ ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖ := by
    constructor
    · rintro ⟨f, hf1, hfn, hfW⟩ w hw
      have h : f ((1 : A) - w) = 1 := by simp [hfW w hw, hf1]
      calc (1 : ℝ) = ‖f ((1 : A) - w)‖ := by rw [h]; simp
        _ ≤ ‖f‖ * ‖(1 : A) - w‖ := f.le_opNorm _
        _ ≤ 1 * ‖(1 : A) - w‖ := by gcongr
        _ = _ := one_mul _
    · intro hw
      have hz : AdmissibleValue W (1 : A) 1 := by
        intro w hw' c d
        have e : w + c • (1 : A) + d • (1 : A) = w + (c + d) • (1 : A) := by
          rw [add_assoc, ← add_smul]
        rw [e, mul_one]
        by_cases hs : c + d = 0
        · rw [hs]; simp
        · have e2 : w + (c + d) • (1 : A) = (c + d) • ((1 : A) - (-((c + d)⁻¹ • w))) := by
            rw [sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul, add_comm]
          rw [e2, norm_smul]
          have := hw (-((c + d)⁻¹ • w)) (W.neg_mem (W.smul_mem _ hw'))
          calc ‖c + d‖ = ‖c + d‖ * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
      obtain ⟨f, hf, -⟩ := hext 1 1 hz
      exact ⟨f, hf⟩
  refine ⟨hex, ?_⟩
  constructor
  · rintro ⟨f, hf, huniq⟩ a
    refine ⟨f a, hadm f hf a, fun z hz => ?_⟩
    obtain ⟨g, hg, hga⟩ := hext a z hz
    rw [← hga, huniq g hg]
  · intro h
    obtain ⟨f, hf⟩ : ∃ f : A →L[ℂ] ℂ, StateVanishing W f := by
      obtain ⟨z, hz, -⟩ := h 1
      obtain ⟨f, hf, -⟩ := hext 1 z hz
      exact ⟨f, hf⟩
    refine ⟨f, hf, fun g hg => ?_⟩
    ext a
    exact (h a).unique (hadm g hg a) (hadm f hf a)
