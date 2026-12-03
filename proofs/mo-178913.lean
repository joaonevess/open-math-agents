import OMAStatements.S_mo_178913

open OMA.S_mo_178913

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_178913.main := by
  intro n ι _ region f hconv
  have hconvI : Convex ℝ (⋂ i, region i) := convex_iInter hconv
  have hnm : NullMeasurableSet (⋂ i, region i) volume := Convex.nullMeasurableSet (μ := volume) hconvI
  have key : ∀ x, (∏ i, (region i).indicator (fun _ => (1 : ℝ)) x) * f x
      = (⋂ i, region i).indicator f x := by
    intro x
    by_cases hx : x ∈ ⋂ i, region i
    · have hall : ∀ i, x ∈ region i := Set.mem_iInter.mp hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hall _)]
    · obtain ⟨i, hi⟩ : ∃ i, x ∉ region i := by simpa [Set.mem_iInter] using hx
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])]
      simp [Set.indicator_of_notMem hx]
  simp_rw [key]
  rw [integral_indicator₀ hnm]
