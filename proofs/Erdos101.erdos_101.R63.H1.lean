import OMAReductions.R_Erdos101_erdos_101_R63
import Mathlib

namespace A8E101R63
open EuclideanGeometry

lemma lm_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = a i + r * (b i - a i) := by
  simp [AffineMap.lineMap_apply_module]
  ring

lemma pt_ext (X Y : ℝ²) (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma na_eq_b (A B₀ C : ℝ²) (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b + c ≠ 0) :
    AffineMap.lineMap A (AffineMap.lineMap B₀ C ((a + b - c) / (2 * a))) ((2 * a) / (a + b + c)) =
      AffineMap.lineMap B₀ (AffineMap.lineMap C A ((b + c - a) / (2 * b)))
        ((2 * b) / (a + b + c)) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

lemma na_eq_c (A B₀ C : ℝ²) (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) (hs : a + b + c ≠ 0) :
    AffineMap.lineMap A (AffineMap.lineMap B₀ C ((a + b - c) / (2 * a))) ((2 * a) / (a + b + c)) =
      AffineMap.lineMap C (AffineMap.lineMap A B₀ ((c + a - b) / (2 * c)))
        ((2 * c) / (a + b + c)) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

lemma ig_eq (A B₀ C : ℝ²) (a b c : ℝ) (ha : a ≠ 0) (hbc : b + c ≠ 0) (hs : a + b + c ≠ 0) :
    AffineMap.lineMap
      (AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)))
      (AffineMap.lineMap A (AffineMap.lineMap B₀ C ((a + b - c) / (2 * a)))
        ((2 * a) / (a + b + c))) (1 / 3 : ℝ) =
      AffineMap.lineMap A (AffineMap.lineMap B₀ C (1 / 2 : ℝ)) (2 / 3 : ℝ) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

lemma sp_eq (A B₀ C : ℝ²) (a b c : ℝ) (ha : a ≠ 0) (hbc : b + c ≠ 0) (hs : a + b + c ≠ 0) :
    AffineMap.lineMap
      (AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)))
      (AffineMap.lineMap A (AffineMap.lineMap B₀ C ((a + b - c) / (2 * a)))
        ((2 * a) / (a + b + c))) (1 / 2 : ℝ) =
      AffineMap.lineMap (AffineMap.lineMap B₀ C (1 / 2 : ℝ))
        (AffineMap.lineMap (AffineMap.lineMap C A (1 / 2 : ℝ)) (AffineMap.lineMap A B₀ (1 / 2 : ℝ))
          (c / (b + c))) ((b + c) / (a + b + c)) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

theorem proof : OMA.R_Erdos101_erdos_101_R63.H1 := by
  intro S B _ A B₀ C hnd
  have hAB : A ≠ B₀ := by rintro rfl; apply hnd; ring
  have hBC : B₀ ≠ C := by rintro rfl; apply hnd; ring
  have hCA : C ≠ A := by rintro rfl; apply hnd; ring
  have ha : 0 < dist B₀ C := dist_pos.2 hBC
  have hb : 0 < dist C A := dist_pos.2 hCA
  have hc : 0 < dist A B₀ := dist_pos.2 hAB
  have t1 : dist A B₀ ≤ dist C A + dist B₀ C := by
    have := dist_triangle A C B₀
    rw [dist_comm A C, dist_comm C B₀] at this
    linarith
  have t2 : dist C A ≤ dist B₀ C + dist A B₀ := by
    have := dist_triangle C B₀ A
    rw [dist_comm C B₀, dist_comm B₀ A] at this
    linarith
  have ha' : dist B₀ C ≠ 0 := ha.ne'
  have hb' : dist C A ≠ 0 := hb.ne'
  have hc' : dist A B₀ ≠ 0 := hc.ne'
  have hbc : dist C A + dist A B₀ ≠ 0 := by positivity
  have hs : dist B₀ C + dist C A + dist A B₀ ≠ 0 := by positivity
  have hdist : dist B₀ (AffineMap.lineMap B₀ C
      ((dist B₀ C + dist C A - dist A B₀) / (2 * dist B₀ C))) =
      (dist B₀ C + dist C A - dist A B₀) / 2 := by
    rw [dist_left_lineMap, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    field_simp
  have hdist2 : dist (AffineMap.lineMap B₀ C
      ((dist B₀ C + dist C A - dist A B₀) / (2 * dist B₀ C))) C =
      (dist B₀ C - dist C A + dist A B₀) / 2 := by
    have h1 : 0 ≤ 1 - (dist B₀ C + dist C A - dist A B₀) / (2 * dist B₀ C) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    rw [dist_lineMap_right, Real.norm_eq_abs, abs_of_nonneg h1]
    field_simp
    ring
  have h5 := ig_eq A B₀ C (dist B₀ C) (dist C A) (dist A B₀) ha' hbc hs
  dsimp only
  refine ⟨?_, ?_, na_eq_b A B₀ C _ _ _ ha' hb' hs, na_eq_c A B₀ C _ _ _ ha' hc' hs, h5, ?_,
    sp_eq A B₀ C _ _ _ ha' hbc hs, ?_⟩
  · rw [hdist, hdist2]
    ring
  · rw [hdist]
    ring
  · rw [← h5, dist_left_lineMap, dist_lineMap_right]
    norm_num
    ring
  · intro L₁ _ L₂ _ L₃ _ hA1 hT1 hB2 hT2 hC3 hT3
    refine ⟨AffineMap.lineMap_mem _ hA1 hT1, ?_, ?_⟩
    · rw [na_eq_b A B₀ C _ _ _ ha' hb' hs]
      exact AffineMap.lineMap_mem _ hB2 hT2
    · rw [na_eq_c A B₀ C _ _ _ ha' hc' hs]
      exact AffineMap.lineMap_mem _ hC3 hT3

end A8E101R63

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R63.H1 := A8E101R63.proof
