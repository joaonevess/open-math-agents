import OMAReductions.R_Erdos101_erdos_101_R56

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

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hAC hB0 hD hBD
  have l1 := hB L₁ hL₁
  have l2 := hB L₂ hL₂
  have e1 : L₁ = line[ℝ, A, C] := line_eq l1 hA hC hAC
  have e2 : L₂ = line[ℝ, B₀, D] := line_eq l2 hB0 hD hBD
  refine ⟨by ring, by ring, ⟨fun h => ?_, fun h => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have dot0 : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1/2 : ℝ) * h
    intro U hU V hV W hW Z hZ
    rw [e1, mem_affineSpan_pair_iff_exists_lineMap_eq] at hU hV
    rw [e2, mem_affineSpan_pair_iff_exists_lineMap_eq] at hW hZ
    obtain ⟨tu, rfl⟩ := hU
    obtain ⟨tv, rfl⟩ := hV
    obtain ⟨tw, rfl⟩ := hW
    obtain ⟨tz, rfl⟩ := hZ
    simp only [comp]
    linear_combination (tv - tu) * (tz - tw) * dot0
  · have := h A hA C hC B₀ hB0 D hD
    linear_combination (-2 : ℝ) * this
  · have dot0 : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1/2 : ℝ) * h
    linear_combination (-((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1))) * dot0
  · have dot0 : (C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1) = 0 := by
      linear_combination (-1/2 : ℝ) * h
    have lag : ((C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0)) ^ 2 =
        ((C 0 - A 0) ^ 2 + (C 1 - A 1) ^ 2) * ((D 0 - B₀ 0) ^ 2 + (D 1 - B₀ 1) ^ 2) := by
      linear_combination (-((C 0 - A 0) * (D 0 - B₀ 0) + (C 1 - A 1) * (D 1 - B₀ 1))) * dot0
    have pu := pos_of_ne (diff_ne hAC)
    have pv := pos_of_ne (diff_ne hBD)
    have hw : (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0) ≠ 0 := by
      intro h0
      rw [h0] at lag
      nlinarith [mul_pos pu pv]
    set w := (C 0 - A 0) * (D 1 - B₀ 1) - (C 1 - A 1) * (D 0 - B₀ 0) with hwdef
    set t := ((B₀ 0 - A 0) * (D 1 - B₀ 1) - (B₀ 1 - A 1) * (D 0 - B₀ 0)) / w with htdef
    set s := ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) / w with hsdef
    have hP1 : AffineMap.lineMap A C t ∈ L₁ := by
      rw [e1]; exact AffineMap.lineMap_mem_affineSpan_pair t A C
    have hPs : AffineMap.lineMap B₀ D s = AffineMap.lineMap A C t := by
      apply ext2
      · simp only [comp, htdef, hsdef]
        field_simp
        rw [hwdef]
        ring
      · simp only [comp, htdef, hsdef]
        field_simp
        rw [hwdef]
        ring
    have hP2 : AffineMap.lineMap A C t ∈ L₂ := by
      rw [← hPs, e2]; exact AffineMap.lineMap_mem_affineSpan_pair s B₀ D
    refine ⟨AffineMap.lineMap A C t, hP1, hP2, fun Q hQ1 hQ2 => ?_⟩
    set P := AffineMap.lineMap A C t
    have c1 := cross_zero l1 hA hC hQ1
    have c2 := cross_zero l1 hA hC hP1
    have c3 := cross_zero l2 hB0 hD hQ2
    have c4 := cross_zero l2 hB0 hD hP2
    have := solve2 (C 0 - A 0) (C 1 - A 1) (D 0 - B₀ 0) (D 1 - B₀ 1) (Q 0 - P 0) (Q 1 - P 1)
      hw (by linear_combination c1 - c2) (by linear_combination c3 - c4)
    exact ext2 (by linarith [this.1]) (by linarith [this.2])
