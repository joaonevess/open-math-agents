import OMAReductions.R_Erdos101_erdos_101_R62
import Mathlib

namespace A8E101R62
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

lemma dist_sq (X Y : ℝ²) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

lemma inc_b (A B₀ C : ℝ²) (a b c : ℝ) (hbc : b + c ≠ 0) (hca : c + a ≠ 0)
    (hs : a + b + c ≠ 0) :
    AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)) =
      AffineMap.lineMap B₀ (AffineMap.lineMap C A (a / (c + a))) ((c + a) / (a + b + c)) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

lemma inc_c (A B₀ C : ℝ²) (a b c : ℝ) (hbc : b + c ≠ 0) (hab : a + b ≠ 0)
    (hs : a + b + c ≠ 0) :
    AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c)) =
      AffineMap.lineMap C (AffineMap.lineMap A B₀ (b / (a + b))) ((a + b) / (a + b + c)) := by
  apply pt_ext <;> simp only [lm_coord] <;> field_simp <;> ring

lemma area_a (A B₀ C : ℝ²) (a b c : ℝ) (hbc : b + c ≠ 0) (hs : a + b + c ≠ 0) :
    let I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
    (a + b + c) * ((B₀ 0 - I 0) * (C 1 - I 1) - (B₀ 1 - I 1) * (C 0 - I 0)) =
      a * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
  intro I
  simp only [I, lm_coord]
  field_simp
  ring

lemma area_b (A B₀ C : ℝ²) (a b c : ℝ) (hbc : b + c ≠ 0) (hs : a + b + c ≠ 0) :
    let I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
    (a + b + c) * ((C 0 - I 0) * (A 1 - I 1) - (C 1 - I 1) * (A 0 - I 0)) =
      b * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
  intro I
  simp only [I, lm_coord]
  field_simp
  ring

lemma area_c (A B₀ C : ℝ²) (a b c : ℝ) (hbc : b + c ≠ 0) (hs : a + b + c ≠ 0) :
    let I := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c / (b + c))) ((b + c) / (a + b + c))
    (a + b + c) * ((A 0 - I 0) * (B₀ 1 - I 1) - (A 1 - I 1) * (B₀ 0 - I 0)) =
      c * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by
  intro I
  simp only [I, lm_coord]
  field_simp
  ring

lemma bis_dot (A B₀ C : ℝ²) (b c : ℝ) (hbc : b + c ≠ 0)
    (hb2 : b ^ 2 = (C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2)
    (hc2 : c ^ 2 = (A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) :
    let D := AffineMap.lineMap B₀ C (c / (b + c))
    b * ((B₀ 0 - A 0) * (D 0 - A 0) + (B₀ 1 - A 1) * (D 1 - A 1)) =
      c * ((C 0 - A 0) * (D 0 - A 0) + (C 1 - A 1) * (D 1 - A 1)) := by
  intro D
  simp only [D, lm_coord]
  have hk : c / (b + c) * (b + c) = c := div_mul_cancel₀ c hbc
  linear_combination (-b * (1 - c / (b + c))) * hc2 + (c * (c / (b + c))) * hb2 +
    ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1) - b * c) * hk

lemma harm (A D : ℝ²) (tI tE : ℝ) (h : tI * (1 - tE) = -((1 - tI) * tE)) :
    dist A (AffineMap.lineMap A D tI) * dist D (AffineMap.lineMap A D tE) =
      dist (AffineMap.lineMap A D tI) D * dist A (AffineMap.lineMap A D tE) := by
  rw [dist_left_lineMap, dist_comm D, dist_lineMap_right, dist_lineMap_right, dist_left_lineMap]
  have key : ‖tI‖ * ‖1 - tE‖ = ‖1 - tI‖ * ‖tE‖ := by
    rw [← norm_mul, ← norm_mul, h, norm_neg]
  linear_combination (dist A D) ^ 2 * key

theorem proof : OMA.R_Erdos101_erdos_101_R62.H1 := by
  intro S B _ A B₀ C hnd
  have hAB : A ≠ B₀ := by rintro rfl; apply hnd; ring
  have hBC : B₀ ≠ C := by rintro rfl; apply hnd; ring
  have hCA : C ≠ A := by rintro rfl; apply hnd; ring
  have ha : 0 < dist B₀ C := dist_pos.2 hBC
  have hb : 0 < dist C A := dist_pos.2 hCA
  have hc : 0 < dist A B₀ := dist_pos.2 hAB
  have ha2 := dist_sq B₀ C
  have hb2 := dist_sq C A
  have hc2 := dist_sq A B₀
  have htri : dist B₀ C < dist C A + dist A B₀ := by
    have key : (dist C A * dist A B₀) ^ 2 =
        ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) ^ 2 +
          ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 := by
      rw [mul_pow, hb2, hc2]
      ring
    have hcr : 0 < ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hnd))
    have hbc0 := mul_pos hb hc
    have hdot : -(dist C A * dist A B₀) <
        (B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1) := by
      by_contra h
      push_neg at h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -((B₀ 0 - A 0) * (C 0 - A 0) +
        (B₀ 1 - A 1) * (C 1 - A 1)) - dist C A * dist A B₀)
        (by linarith : (0 : ℝ) ≤ -((B₀ 0 - A 0) * (C 0 - A 0) +
        (B₀ 1 - A 1) * (C 1 - A 1)) + dist C A * dist A B₀)]
    have hsq : dist B₀ C ^ 2 < (dist C A + dist A B₀) ^ 2 := by
      have e : dist B₀ C ^ 2 = dist C A ^ 2 + dist A B₀ ^ 2 -
          2 * ((B₀ 0 - A 0) * (C 0 - A 0) + (B₀ 1 - A 1) * (C 1 - A 1)) := by
        rw [ha2, hb2, hc2]
        ring
      rw [e]
      nlinarith
    nlinarith
  have hbc : dist C A + dist A B₀ ≠ 0 := by positivity
  have hca : dist A B₀ + dist B₀ C ≠ 0 := by positivity
  have hab : dist B₀ C + dist C A ≠ 0 := by positivity
  have hs : dist B₀ C + dist C A + dist A B₀ ≠ 0 := by positivity
  have hex : dist C A + dist A B₀ - dist B₀ C ≠ 0 := by linarith
  have hI := inc_b A B₀ C _ _ _ hbc hca hs
  have hI2 := inc_c A B₀ C _ _ _ hbc hab hs
  dsimp only
  refine ⟨htri, ?_, bis_dot A B₀ C _ _ hbc hb2 hc2, hI, hI2,
    area_a A B₀ C _ _ _ hbc hs, area_b A B₀ C _ _ _ hbc hs, area_c A B₀ C _ _ _ hbc hs,
    harm A _ _ _ ?_, ?_⟩
  · have hk0 : 0 ≤ dist A B₀ / (dist C A + dist A B₀) := by positivity
    have hk1 : 0 ≤ 1 - dist A B₀ / (dist C A + dist A B₀) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    rw [dist_left_lineMap, dist_lineMap_right, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hk0, abs_of_nonneg hk1]
    field_simp
    ring
  · field_simp
    ring
  · intro L₁ _ L₂ _ L₃ _ hA1 hD1 hB2 hD2 hC3 hD3
    refine ⟨AffineMap.lineMap_mem _ hA1 hD1, ?_, ?_, AffineMap.lineMap_mem _ hA1 hD1⟩
    · rw [hI]
      exact AffineMap.lineMap_mem _ hB2 hD2
    · rw [hI2]
      exact AffineMap.lineMap_mem _ hC3 hD3

end A8E101R62

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R62.H1 := A8E101R62.proof
