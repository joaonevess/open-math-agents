import OMAReductions.R_Erdos501_erdos_501_R1
import Mathlib

namespace A8E501R1

theorem nbhd (B : Set ℝ) (hb : Bornology.IsBounded B)
    (hB : MeasureTheory.volume.toOuterMeasure B < 1) :
    ∃ V : Set ℝ, ∃ r : ℝ, B ⊆ V ∧ IsOpen V ∧ V ⊆ Set.Ioo (-r) r ∧
      MeasureTheory.volume V < 1 := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp hb
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hr
  have hB' : MeasureTheory.volume B < 1 := hB
  obtain ⟨W, hBW, hWo, hWm⟩ := Set.exists_isOpen_lt_of_lt B 1 hB'
  refine ⟨W ∩ Set.Ioo (-r) r, r, Set.subset_inter hBW hr, hWo.inter isOpen_Ioo,
    Set.inter_subset_right, lt_of_le_of_lt (MeasureTheory.measure_mono Set.inter_subset_left) hWm⟩

end A8E501R1

theorem OMA.solution : OMA.R_Erdos501_erdos_501_R1.H1 := by
  intro h2 A hb hA
  choose V r hAV hVo hVr hVm using fun x => A8E501R1.nbhd (A x) (hb x) (hA x)
  obtain ⟨f, hf, hfU⟩ := h2 V r hVo hVr hVm
  refine ⟨Set.range f, Set.infinite_range_of_injective hf, ?_⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij hmem
  have hne : i ≠ j := fun h => hij (h ▸ rfl)
  exact hfU i j hne (hAV (f j) hmem)
