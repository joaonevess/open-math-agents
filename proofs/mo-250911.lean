import OMAStatements.S_mo_250911

open MeasureTheory
open scoped ENNReal

namespace ZetaAux

open OMA.S_mo_250911

lemma swap_step {d N : ℕ} (f : Config d N → ℝ≥0∞) (φ : Phase d → ℝ≥0∞)
    (hf : Measurable f) (hφ : Measurable φ)
    (hsymm : ∀ (σ : Equiv.Perm (Fin (N + 1))) (ω : Config d N), f (ω ∘ σ) = f ω)
    (i : Fin (N + 1)) :
    ∫⁻ ω, φ (ω i) * f ω ∂(configMeasure d N) =
      ∫⁻ ω, φ (ω 0) * f ω ∂(configMeasure d N) := by
  set σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap 0 i with hσ
  let T : Config d N ≃ᵐ Config d N :=
    MeasurableEquiv.arrowCongr' σ (MeasurableEquiv.refl (Phase d))
  have hT : MeasurePreserving T (configMeasure d N) (configMeasure d N) :=
    measurePreserving_arrowCongr' (fun _ => (volume : Measure (Phase d)))
      (fun _ => (volume : Measure (Phase d))) σ (MeasurableEquiv.refl _)
      (fun _ => MeasurePreserving.id _)
  have hTa : ∀ (a : Config d N) (j : Fin (N + 1)), T a j = a (σ.symm j) := fun a j => rfl
  have h := hT.lintegral_comp_emb T.measurableEmbedding (fun ω : Config d N => φ (ω 0) * f ω)
  rw [← h]
  congr 1
  funext ω
  have e1 : T ω = ω ∘ σ.symm := funext fun j => hTa ω j
  have e2 : σ.symm 0 = i := by simp [hσ]
  simp only [hTa, e2, e1, hsymm σ.symm ω]

lemma first_step {d N : ℕ} (f : Config d N → ℝ≥0∞) (φ : Phase d → ℝ≥0∞)
    (hf : Measurable f) (hφ : Measurable φ) :
    ∫⁻ ω, φ (ω 0) * f ω ∂(configMeasure d N) =
      ∫⁻ z, φ z * firstMarginal f z ∂(volume : Measure (Phase d)) := by
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (N + 1) => (volume : Measure (Phase d))) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Phase d) 0 with he
  have hg : Measurable (fun p : Phase d × (Fin N → Phase d) =>
      φ p.1 * f (e.symm p)) :=
    (hφ.comp measurable_fst).mul (hf.comp e.symm.measurable)
  have h := hmp.lintegral_comp_emb e.measurableEmbedding
    (fun p : Phase d × (Fin N → Phase d) => φ p.1 * f (e.symm p))
  have h' : ∫⁻ ω, φ (ω 0) * f ω ∂(configMeasure d N) =
      ∫⁻ p, φ p.1 * f (e.symm p) ∂((volume : Measure (Phase d)).prod
        (Measure.pi fun _ : Fin N => (volume : Measure (Phase d)))) := by
    rw [← h]
    congr 1
    funext ω
    simp only [he, MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
    simp
    congr 1
    exact congrArg f (Fin.cons_self_tail ω).symm
  rw [h', lintegral_prod _ hg.aemeasurable]
  congr 1
  funext z
  have hm : Measurable (fun rest : Fin N → Phase d => f (Fin.cons z rest)) :=
    hf.comp (measurable_pi_iff.2 fun j => by
      refine Fin.cases ?_ (fun k => ?_) j
      · simp
      · simp [measurable_pi_apply])
  have : ∀ rest : Fin N → Phase d, φ z * f (Fin.cons z rest) = φ (z, rest).1 * f (e.symm (z, rest)) := by
    intro rest
    simp [he]
    rfl
  rw [firstMarginal, ← lintegral_const_mul _ hm]
  congr 1
  funext rest
  simpa [he] using (this rest).symm

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_250911.main := by
  intro d N f φ hf hφ hsymm hnorm
  have hmeasI : ∀ i : Fin (N + 1), Measurable (fun ω : OMA.S_mo_250911.Config d N => φ (ω i) * f ω) :=
    fun i => (hφ.comp (measurable_pi_apply i)).mul hf
  have hemp : Measurable (OMA.S_mo_250911.empirical (d := d) (N := N) φ) :=
    Measurable.const_mul (Finset.measurable_sum _ fun i _ => hφ.comp (measurable_pi_apply i)) _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf hemp]
  simp only [Pi.mul_apply]
  have hcalc : ∫⁻ ω, f ω * OMA.S_mo_250911.empirical φ ω ∂(OMA.S_mo_250911.configMeasure d N) =
      ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1),
        ∫⁻ ω, φ (ω i) * f ω ∂(OMA.S_mo_250911.configMeasure d N) := by
    have : ∀ ω : OMA.S_mo_250911.Config d N, f ω * OMA.S_mo_250911.empirical φ ω =
        ((N + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i : Fin (N + 1), φ (ω i) * f ω := by
      intro ω
      simp only [OMA.S_mo_250911.empirical]
      rw [mul_left_comm, mul_comm (f ω), Finset.sum_mul]
    simp_rw [this]
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hmeasI i),
      lintegral_finsetSum _ fun i _ => hmeasI i]
  rw [hcalc]
  have hall : ∀ i : Fin (N + 1),
      ∫⁻ ω, φ (ω i) * f ω ∂(OMA.S_mo_250911.configMeasure d N) =
        ∫⁻ z, φ z * OMA.S_mo_250911.firstMarginal f z ∂(volume : MeasureTheory.Measure (OMA.S_mo_250911.Phase d)) :=
    fun i => (ZetaAux.swap_step f φ hf hφ hsymm i).trans (ZetaAux.first_step f φ hf hφ)
  simp_rw [hall]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
