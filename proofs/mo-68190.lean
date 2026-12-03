import OMAStatements.S_mo_68190
import Mathlib

open MeasureTheory

universe u

namespace ZetaAux
open OMA.S_mo_68190 MeasureTheory

lemma key {Ω : Type u} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ m₀) (A E : Set Ω) (hE : MeasurableSet[m₀] E) :
    (∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ) =
      (∫ x, (μ[eventIndicator E | m]) x * (μ[eventIndicator A | m]) x ∂μ) := by
  have hg : StronglyMeasurable[m] (μ[eventIndicator A | m]) := stronglyMeasurable_condExp
  have hint : Integrable (eventIndicator E) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hbound : ∀ᵐ x ∂μ, ‖(μ[eventIndicator A | m]) x‖ ≤ 1 := by
    have h := ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := m) (R := (1 : ℝ)) (f := eventIndicator A)
      (Filter.Eventually.of_forall (fun x => by
        unfold eventIndicator
        by_cases hx : x ∈ A <;> simp [hx]))
    filter_upwards [h] with x hx
    simpa using hx
  have h := condExp_stronglyMeasurable_mul_of_bound hm hg hint 1 hbound
  calc (∫ x, eventIndicator E x * (μ[eventIndicator A | m]) x ∂μ)
      = ∫ x, ((μ[eventIndicator A | m]) * eventIndicator E) x ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        simp [mul_comm]
    _ = ∫ x, (μ[((μ[eventIndicator A | m]) * eventIndicator E) | m]) x ∂μ :=
        (integral_condExp hm).symm
    _ = ∫ x, ((μ[eventIndicator A | m]) * (μ[eventIndicator E | m])) x ∂μ :=
        integral_congr_ae h
    _ = _ := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
        simp [mul_comm]

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_68190.main := by
  intro Ω m₀ μ _ m hm A E hA hE
  have h1 := @ZetaAux.key Ω m₀ μ _ m hm A E hE
  have h2 := @ZetaAux.key Ω m₀ μ _ m hm E A hA
  refine ⟨h1, ?_⟩
  rw [h1, h2]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp [mul_comm]
