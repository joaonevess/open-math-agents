import OMAReductions.R_Erdos101_erdos_101_R55

namespace A5E101

open EuclideanGeometry

lemma comp (A B : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap A B t) i = A i + t * (B i - A i) := by
  rw [AffineMap.lineMap_apply_module]
  simp
  ring

lemma ext2 {P Q : ℝ²} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma cross_zero {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 S)
    {X Y Z : ℝ²} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  unfold linesWithPointsFor at hL
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [comp]
  ring

lemma line_eq {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : L = line[ℝ, p, q] := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne).symm

lemma solve2 (d0 d1 e0 e1 u0 u1 : ℝ) (h : d0 * e1 - d1 * e0 ≠ 0)
    (h0 : d0 * u1 - d1 * u0 = 0) (h1 : e0 * u1 - e1 * u0 = 0) : u0 = 0 ∧ u1 = 0 := by
  have hu0 : u0 * (d0 * e1 - d1 * e0) = 0 := by linear_combination e0 * h0 - d0 * h1
  have hu1 : u1 * (d0 * e1 - d1 * e0) = 0 := by linear_combination e1 * h0 - d1 * h1
  exact ⟨(mul_eq_zero.mp hu0).resolve_right h, (mul_eq_zero.mp hu1).resolve_right h⟩

lemma pos_of_ne {u0 u1 : ℝ} (h : u0 ≠ 0 ∨ u1 ≠ 0) : 0 < u0 ^ 2 + u1 ^ 2 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg u1]
  · have := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg u0]

lemma diff_ne {A C : ℝ²} (h : A ≠ C) : C 0 - A 0 ≠ 0 ∨ C 1 - A 1 ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (ext2 (by linarith [hc.1]) (by linarith [hc.2]))

end A5E101

open A5E101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R55.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hB0 hD G₁ G₂ M₁ M₂ M₃ M₄
  have hG1 : G₁ ∈ L₁ := AffineMap.lineMap_mem _ hA hC
  have hG2 : G₂ ∈ L₂ := AffineMap.lineMap_mem _ hB0 hD
  have key : ((A 0 - B₀ 0) ^ 2 + (A 1 - B₀ 1) ^ 2) +
        ((B₀ 0 - C 0) ^ 2 + (B₀ 1 - C 1) ^ 2) +
        ((C 0 - D 0) ^ 2 + (C 1 - D 1) ^ 2) +
        ((D 0 - A 0) ^ 2 + (D 1 - A 1) ^ 2) =
        ((A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2) +
          ((B₀ 0 - D 0) ^ 2 + (B₀ 1 - D 1) ^ 2) +
          4 * ((G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2) := by
    simp only [G₁, G₂, comp]
    ring
  refine ⟨hG1, hG2, ?_, ?_, ?_, key, ?_⟩
  · apply ext2 <;> simp only [G₁, G₂, M₁, M₃, comp] <;> ring
  · apply ext2 <;> simp only [G₁, G₂, M₂, M₄, comp] <;> ring
  · simp only [M₁, M₂, M₄, comp]
    ring
  · intro h
    have hsq : (G₁ 0 - G₂ 0) ^ 2 + (G₁ 1 - G₂ 1) ^ 2 = 0 := by linarith
    have a0 : (G₁ 0 - G₂ 0) ^ 2 = 0 := by nlinarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have a1 : (G₁ 1 - G₂ 1) ^ 2 = 0 := by nlinarith [sq_nonneg (G₁ 0 - G₂ 0), sq_nonneg (G₁ 1 - G₂ 1)]
    have e0 : G₁ 0 = G₂ 0 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp a0)
    have e1 : G₁ 1 = G₂ 1 := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp a1)
    have hGG : G₁ = G₂ := ext2 e0 e1
    refine ⟨hGG, hG1, ?_⟩
    rw [hGG]
    exact hG2

