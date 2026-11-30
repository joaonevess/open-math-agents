import OMAReductions.R_Erdos101_erdos_101_R60
import Mathlib

open AffineMap

namespace A7E101R60

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : lineMap P Q r = (1 - r) • P + r • Q :=
  AffineMap.lineMap_apply_module P Q r

lemma lm0 (P Q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (lineMap P Q r : EuclideanSpace ℝ (Fin 2)) 0 = (1 - r) * P 0 + r * Q 0 := by
  rw [lm]; simp

lemma lm1 (P Q : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (lineMap P Q r : EuclideanSpace ℝ (Fin 2)) 1 = (1 - r) * P 1 + r * Q 1 := by
  rw [lm]; simp

end A7E101R60

open A7E101R60 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R60.H1 := by
  intro S B _ L₁ _ L₂ _ L₃ _ A B₀ C
  dsimp only
  intro hA hM1 hB hM2 hC hM3
  have eG2 : lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      lineMap B₀ (lineMap C A (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
    simp only [lm]; module
  have eG3 : lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      lineMap C (lineMap A B₀ (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
    simp only [lm]; module
  have eG4 : lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) =
      lineMap (lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 : ℝ)) A (2 / 3 : ℝ) := by
    simp only [lm]; module
  have e5 : lineMap (lineMap B₀ (lineMap C A (1 / 2 : ℝ)) (2 : ℝ))
      (lineMap C (lineMap A B₀ (1 / 2 : ℝ)) (2 : ℝ)) (1 / 2 : ℝ) = A := by
    simp only [lm]; module
  have e6 : lineMap (lineMap C (lineMap A B₀ (1 / 2 : ℝ)) (2 : ℝ))
      (lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 : ℝ)) (1 / 2 : ℝ) = B₀ := by
    simp only [lm]; module
  have e7 : lineMap (lineMap A (lineMap B₀ C (1 / 2 : ℝ)) (2 : ℝ))
      (lineMap B₀ (lineMap C A (1 / 2 : ℝ)) (2 : ℝ)) (1 / 2 : ℝ) = C := by
    simp only [lm]; module
  refine ⟨AffineMap.lineMap_mem _ hA hM1, ?_, ?_, AffineMap.lineMap_mem _ hA hM1,
    AffineMap.lineMap_mem _ hB hM2, AffineMap.lineMap_mem _ hC hM3, eG2, eG3, eG4, e5, e6, e7,
    ?_, ?_, ?_, ?_⟩
  · rw [eG2]; exact AffineMap.lineMap_mem _ hB hM2
  · rw [eG3]; exact AffineMap.lineMap_mem _ hC hM3
  · simp only [lm0, lm1]; ring
  · simp only [lm0, lm1]; ring
  · rw [dist_left_lineMap, dist_lineMap_right]
    norm_num
    ring
  · rw [dist_left_lineMap, dist_lineMap_right, dist_comm (lineMap B₀ C (1 / 2 : ℝ)),
      dist_lineMap_right, dist_left_lineMap]
    norm_num
    ring
