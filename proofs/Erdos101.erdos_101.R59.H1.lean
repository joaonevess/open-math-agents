import OMAReductions.R_Erdos101_erdos_101_R59

namespace A8E101R59
open EuclideanGeometry

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

theorem proof : OMA.R_Erdos101_erdos_101_R59.H1 := by
  refine ⟨?_, ?_⟩
  · intro A B₀ X
    simp only [lm_coord]
    ring
  · intro S B _ L₁ _ L₂ _ L₃ _ M₁ _ M₂ _ M₃ _ A B₀ C H hB1 hC1 hC2 hA2 hA3 hB3 hA4 hH4 hB5 hH5
      hC6 hH6 e1 e2
    dsimp only
    refine ⟨AffineMap.lineMap_mem _ hB1 hC1, AffineMap.lineMap_mem _ hC2 hA2,
      AffineMap.lineMap_mem _ hA3 hB3, AffineMap.lineMap_mem _ hA4 hH4,
      AffineMap.lineMap_mem _ hB5 hH5, AffineMap.lineMap_mem _ hC6 hH6, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    · linear_combination -e1 - e2
    · linear_combination 2 * e2
    · linear_combination -2 * e1 - 2 * e2
    · simp only [lm_coord]; linear_combination (1/4) * e2
    · simp only [lm_coord]; linear_combination (-1/4) * e1
    · simp only [lm_coord]; linear_combination (1/4) * e2
    · simp only [lm_coord]; linear_combination (-1/4) * e1
    · simp only [lm_coord]; ring

end A8E101R59

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R59.H1 := A8E101R59.proof
