import OMAStatements.S_mo_278530
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s h
  have hpt : ∀ x, Filter.Tendsto (fun n => s n x) Filter.atTop (nhds (f x)) := fun x => h.tendsto_at x
  have hmeas : MeasureTheory.AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n => (s n).aestronglyMeasurable)
      (Filter.Eventually.of_forall hpt)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp h 1 one_pos).exists
  obtain ⟨C, hC⟩ := (s N).exists_forall_norm_le
  have hfC : ∀ x, ‖f x‖ ≤ C + 1 := by
    intro x
    have h1 := hN x
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (f x) (s N x)
    have h3 := hC x
    linarith
  have hint : MeasureTheory.Integrable f μ :=
    MeasureTheory.Integrable.of_bound hmeas (C + 1) (Filter.Eventually.of_forall hfC)
  refine ⟨hint, ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, ∀ x, dist (f x) (s n x) < 1 :=
    Metric.tendstoUniformly_iff.mp h 1 one_pos
  have key := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := Filter.atTop) (F := fun n x => s n x) (f := f) (fun _ => C + 2)
    (Filter.Eventually.of_forall fun n => (s n).aestronglyMeasurable)
    (by
      filter_upwards [hev] with n hn
      refine Filter.Eventually.of_forall fun x => ?_
      have h1 := hn x
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (s n x) (f x)
      rw [norm_sub_rev] at h2
      have h3 := hfC x
      linarith)
    (MeasureTheory.integrable_const _)
    (Filter.Eventually.of_forall hpt)
  refine key.congr fun n => ?_
  exact (MeasureTheory.SimpleFunc.integral_eq_integral (s n) (MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure _)).symm
