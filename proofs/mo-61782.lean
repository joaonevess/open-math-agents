import OMAStatements.S_mo_61782
import Mathlib

namespace ZetaAux

lemma pos_mul (a s ε : ℝ) (hs : s = 1 ∨ s = -1) (hε : ε < 1) (h : |a - s| ≤ ε) : 0 < a * s := by
  rcases hs with rfl | rfl
  · have := (abs_le.mp h).1
    linarith
  · have := (abs_le.mp h).2
    linarith

lemma det_ne (a b c d s1 s2 s3 s4 ε : ℝ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) (h4 : s4 = 1 ∨ s4 = -1) (hε : ε < 1)
    (ha : |a - s1| ≤ ε) (hb : |b - s2| ≤ ε) (hc : |c - s3| ≤ ε) (hd : |d - s4| ≤ ε)
    (hs : s1 * s4 = -(s2 * s3)) : a * d - b * c ≠ 0 := by
  have pa := pos_mul a s1 ε h1 hε ha
  have pb := pos_mul b s2 ε h2 hε hb
  have pc := pos_mul c s3 ε h3 hε hc
  have pd := pos_mul d s4 ε h4 hε hd
  have key : (a * d - b * c) * (s1 * s4) = (a * s1) * (d * s4) + (b * s2) * (c * s3) := by
    linear_combination (-(b * c)) * hs
  intro h0
  rw [h0, zero_mul] at key
  nlinarith [mul_pos pa pd, mul_pos pb pc]

lemma eq_of_ne_neg (s1 s2 s3 s4 : ℝ) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1)
    (h3 : s3 = 1 ∨ s3 = -1) (h4 : s4 = 1 ∨ s4 = -1) (h : s1 * s4 ≠ -(s2 * s3)) :
    s1 * s4 = s2 * s3 := by
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;>
    rcases h4 with rfl | rfl <;> (try norm_num at h) <;> norm_num

lemma sq_pm (s : ℝ) (h : s = 1 ∨ s = -1) : s * s = 1 := by
  rcases h with rfl | rfl <;> norm_num

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_61782.main := by
  intro m n M hM hr ε hε0 hε1
  have hmn : ∃ i i' : Fin m, ∃ j j' : Fin n, M i j * M i' j' = -(M i j' * M i' j) := by
    by_contra hcon
    simp only [not_exists] at hcon
    have hm : 0 < m := by
      by_contra h0
      have h1 := Matrix.rank_le_card_height M
      simp only [Fintype.card_fin] at h1
      omega
    have hn : 0 < n := by
      by_contra h0
      have h1 := Matrix.rank_le_card_width M
      simp only [Fintype.card_fin] at h1
      omega
    let i0 : Fin m := ⟨0, hm⟩
    let j0 : Fin n := ⟨0, hn⟩
    have hM2 : M = Matrix.vecMulVec (fun i => M i0 j0 * M i j0) (fun j => M i0 j) := by
      ext i j
      have e := ZetaAux.eq_of_ne_neg _ _ _ _ (hM i j) (hM i j0) (hM i0 j) (hM i0 j0) (hcon i i0 j j0)
      have sq := ZetaAux.sq_pm _ (hM i0 j0)
      simp only [Matrix.vecMulVec_apply]
      linear_combination (M i0 j0) * e - (M i j) * sq
    have h3 := Matrix.rank_vecMulVec_le (fun i => M i0 j0 * M i j0) (fun j => M i0 j)
    rw [← hM2, hr] at h3
    omega
  obtain ⟨i, i', j, j', hs⟩ := hmn
  refine ⟨?_, M, fun i j => by simp [hε0], hr⟩
  intro A hA
  have hdet : (A.submatrix ![i, i'] ![j, j']).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ZetaAux.det_ne _ _ _ _ _ _ _ _ ε (hM i j) (hM i j') (hM i' j) (hM i' j') hε1
      (hA i j) (hA i j') (hA i' j) (hA i' j') hs
  have h2 := Matrix.rank_of_det_ne_zero hdet
  have h3 := Matrix.rank_submatrix_le A ![i, i'] ![j, j']
  simp only [Fintype.card_fin] at h2
  omega
