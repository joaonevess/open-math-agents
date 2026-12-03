import OMAStatements.S_mo_298556
import Mathlib

namespace Z298556

open MeasureTheory ProbabilityTheory

theorem mainproof :
    ∀ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ),
    StronglyAdapted ℱ X → (∀ n, Integrable (X n) μ) →
    (∀ n, |μ[X (n + 1) | ℱ n]| ≤ᵐ[μ] |X n|) →
    let A : ℕ → Ω → ℝ := fun n =>
      ∑ i ∈ Finset.range n, (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|)
    Supermartingale (fun n => (fun ω => |X n ω|) - A n) ℱ μ ∧
    (∀ᵐ ω ∂μ, Monotone (fun n => A n ω)) ∧
    Martingale (martingalePart X ℱ μ) ℱ μ := by
  intro Ω m μ _ ℱ X hadp hint hcond A
  have hgnn : ∀ i, 0 ≤ᵐ[μ] (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) := by
    intro i
    filter_upwards [abs_condExp_ae_le_condExp_abs (m := ℱ i) (μ := μ) (X (i + 1))] with ω hω
    simp only [Pi.zero_apply, Pi.sub_apply]
    have : |X (i + 1)| = fun ω => |X (i + 1) ω| := rfl
    rw [this] at hω
    exact sub_nonneg.mpr hω
  have hAsucc : ∀ n ω, A (n + 1) ω = A n ω +
      (μ[(fun ω => |X (n + 1) ω|) | ℱ n] ω - |μ[X (n + 1) | ℱ n] ω|) := by
    intro n ω
    simp only [A, Finset.sum_range_succ, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    rfl
  refine ⟨?_, ?_, martingale_martingalePart hadp hint⟩
  · have hmeasg : ∀ i, StronglyMeasurable[ℱ i]
        (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) := by
      intro i
      exact stronglyMeasurable_condExp.sub
        (show StronglyMeasurable[ℱ i] (fun x => |(μ[X (i + 1) | ℱ i]) x|) by
          simpa [Real.norm_eq_abs] using (stronglyMeasurable_condExp (m := ℱ i) (μ := μ)
            (f := X (i + 1))).norm)
    have hmeasA : ∀ n, StronglyMeasurable[ℱ n] (A n) := by
      intro n
      simp only [A]
      refine Finset.stronglyMeasurable_sum _ fun i hi => ?_
      exact (hmeasg i).mono (ℱ.mono (by have := Finset.mem_range.mp hi; omega))
    have hintg : ∀ i, Integrable (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) μ := by
      intro i
      exact integrable_condExp.sub integrable_condExp.abs
    have hintA : ∀ n, Integrable (A n) μ := by
      intro n
      simp only [A]
      exact integrable_finsetSum' _ fun i _ => hintg i
    refine supermartingale_nat ?_ ?_ ?_
    · intro n
      exact (show StronglyMeasurable[ℱ n] (fun ω => |X n ω|) by
        simpa [Real.norm_eq_abs] using (hadp n).norm).sub (hmeasA n)
    · intro n
      exact (hint n).abs.sub (hintA n)
    · intro n
      have ha : Integrable (fun ω => |X (n + 1) ω|) μ := (hint (n + 1)).abs
      have hb : Integrable (μ[(fun ω => |X (n + 1) ω|) | ℱ n]) μ := integrable_condExp
      have hc : Integrable (|μ[X (n + 1) | ℱ n]|) μ := integrable_condExp.abs
      have hcm : StronglyMeasurable[ℱ n] (|μ[X (n + 1) | ℱ n]|) :=
        show StronglyMeasurable[ℱ n] (fun x => |(μ[X (n + 1) | ℱ n]) x|) by
          simpa [Real.norm_eq_abs] using (stronglyMeasurable_condExp (m := ℱ n) (μ := μ)
            (f := X (n + 1))).norm
      have hfun : ((fun ω => |X (n + 1) ω|) - A (n + 1)) =
          ((fun ω => |X (n + 1) ω|) - μ[(fun ω => |X (n + 1) ω|) | ℱ n]
            + |μ[X (n + 1) | ℱ n]|) - A n := by
        funext ω
        rw [Pi.sub_apply, hAsucc]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.abs_apply]
        ring
      show μ[((fun ω => |X (n + 1) ω|) - A (n + 1)) | ℱ n] ≤ᵐ[μ] ((fun ω => |X n ω|) - A n)
      rw [hfun]
      have e1 := condExp_sub ((ha.sub hb).add hc) (hintA n) (ℱ n)
      have e2 := condExp_add (ha.sub hb) hc (ℱ n)
      have e3 := condExp_sub ha hb (ℱ n)
      have e4 : μ[A n | ℱ n] = A n :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hmeasA n) (hintA n)
      have e5 : μ[(|μ[X (n + 1) | ℱ n]|) | ℱ n] = |μ[X (n + 1) | ℱ n]| :=
        condExp_of_stronglyMeasurable (ℱ.le n) hcm hc
      have e6 : μ[μ[(fun ω => |X (n + 1) ω|) | ℱ n] | ℱ n]
          = μ[(fun ω => |X (n + 1) ω|) | ℱ n] :=
        condExp_of_stronglyMeasurable (ℱ.le n) stronglyMeasurable_condExp integrable_condExp
      filter_upwards [e1, e2, e3, hcond n] with ω h1 h2 h3 h4
      simp only [Pi.sub_apply, Pi.add_apply, Pi.abs_apply, e4, e5, e6] at h1 h2 h3 h4 ⊢
      linarith
  · have h1 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ (μ[(fun ω => |X (i + 1) ω|) | ℱ i] - |μ[X (i + 1) | ℱ i]|) ω :=
      ae_all_iff.mpr hgnn
    filter_upwards [h1] with ω hω
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hAsucc]
    have := hω n
    simp only [Pi.sub_apply, Pi.abs_apply] at this
    linarith

end Z298556

theorem OMA.solution : type_of% @OMA.S_mo_298556.main := Z298556.mainproof
