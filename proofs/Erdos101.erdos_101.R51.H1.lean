import OMAReductions.R_Erdos101_erdos_101_R51

open EuclideanGeometry

namespace A5E101R51

lemma comp (A B : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap A B t) i = A i + t * (B i - A i) := by
  rw [AffineMap.lineMap_apply_module]
  simp
  ring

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

lemma ext2 {P Q : ℝ²} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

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

end A5E101R51

open A5E101R51

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R51.H1 := by
  intro S B hB A B₀ C Δ a₂ b₂ c₂ hΔ L₁ hL₁ L₂ hL₂ L₃ hL₃ hA1 hD1 hB2 hD2 hC3 hD3
  have eΔ : Δ = (B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0) := rfl
  have ea : a₂ = (C 0 - B₀ 0) ^ 2 + (C 1 - B₀ 1) ^ 2 := rfl
  have eb : b₂ = (A 0 - C 0) ^ 2 + (A 1 - C 1) ^ 2 := rfl
  have ec : c₂ = (B₀ 0 - A 0) ^ 2 + (B₀ 1 - A 1) ^ 2 := rfl
  clear_value Δ a₂ b₂ c₂
  have hc : 0 < c₂ := by
    rw [ec]; apply pos_of_ne
    by_contra hcon
    push Not at hcon
    apply hΔ; rw [eΔ, hcon.1, hcon.2]; ring
  have ha : 0 < a₂ := by
    rw [ea]; apply pos_of_ne
    by_contra hcon
    push Not at hcon
    apply hΔ; rw [eΔ]
    linear_combination (B₀ 0 - A 0) * hcon.2 - (B₀ 1 - A 1) * hcon.1
  have hb : 0 < b₂ := by
    rw [eb]; apply pos_of_ne
    by_contra hcon
    push Not at hcon
    apply hΔ; rw [eΔ]
    linear_combination (B₀ 1 - A 1) * hcon.1 - (B₀ 0 - A 0) * hcon.2
  have hS : 0 < a₂ + b₂ + c₂ := by linarith
  have l1 := hB L₁ hL₁
  have l2 := hB L₂ hL₂
  have l3 := hB L₃ hL₃
  have ht1 : c₂ / (b₂ + c₂) * (b₂ + c₂) = c₂ := div_mul_cancel₀ _ (by linarith)
  have ht2 : a₂ / (c₂ + a₂) * (c₂ + a₂) = a₂ := div_mul_cancel₀ _ (by linarith)
  have ht3 : b₂ / (a₂ + b₂) * (a₂ + b₂) = b₂ := div_mul_cancel₀ _ (by linarith)
  -- the intersection of the first two cevians is the symmedian point
  have key : ∀ Q : ℝ², Q ∈ L₁ → Q ∈ L₂ →
      (a₂ + b₂ + c₂) * Q 0 = a₂ * A 0 + b₂ * B₀ 0 + c₂ * C 0 ∧
      (a₂ + b₂ + c₂) * Q 1 = a₂ * A 1 + b₂ * B₀ 1 + c₂ * C 1 := by
    intro Q hQ1 hQ2
    have h1 := cross_zero l1 hA1 hD1 hQ1
    have h2 := cross_zero l2 hB2 hD2 hQ2
    simp only [comp] at h1 h2
    have hd : (b₂ * (B₀ 0 - A 0) + c₂ * (C 0 - A 0)) * (Q 1 - A 1) -
        (b₂ * (B₀ 1 - A 1) + c₂ * (C 1 - A 1)) * (Q 0 - A 0) = 0 := by
      linear_combination (b₂ + c₂) * h1 -
        ((C 0 - B₀ 0) * (Q 1 - A 1) - (C 1 - B₀ 1) * (Q 0 - A 0)) * ht1
    have he : (c₂ * (C 0 - B₀ 0) + a₂ * (A 0 - B₀ 0)) * (Q 1 - B₀ 1) -
        (c₂ * (C 1 - B₀ 1) + a₂ * (A 1 - B₀ 1)) * (Q 0 - B₀ 0) = 0 := by
      linear_combination (c₂ + a₂) * h2 -
        ((A 0 - C 0) * (Q 1 - B₀ 1) - (A 1 - C 1) * (Q 0 - B₀ 0)) * ht2
    have hdet : (b₂ * (B₀ 0 - A 0) + c₂ * (C 0 - A 0)) * (c₂ * (C 1 - B₀ 1) + a₂ * (A 1 - B₀ 1)) -
        (b₂ * (B₀ 1 - A 1) + c₂ * (C 1 - A 1)) * (c₂ * (C 0 - B₀ 0) + a₂ * (A 0 - B₀ 0)) ≠ 0 := by
      have : (b₂ * (B₀ 0 - A 0) + c₂ * (C 0 - A 0)) * (c₂ * (C 1 - B₀ 1) + a₂ * (A 1 - B₀ 1)) -
          (b₂ * (B₀ 1 - A 1) + c₂ * (C 1 - A 1)) * (c₂ * (C 0 - B₀ 0) + a₂ * (A 0 - B₀ 0)) =
          c₂ * (a₂ + b₂ + c₂) * Δ := by
        rw [eΔ]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero hc.ne' hS.ne') hΔ
    obtain ⟨u0, u1⟩ := solve2 _ _ _ _
      ((a₂ + b₂ + c₂) * Q 0 - (a₂ * A 0 + b₂ * B₀ 0 + c₂ * C 0))
      ((a₂ + b₂ + c₂) * Q 1 - (a₂ * A 1 + b₂ * B₀ 1 + c₂ * C 1)) hdet
      (by linear_combination (a₂ + b₂ + c₂) * hd) (by linear_combination (a₂ + b₂ + c₂) * he)
    exact ⟨by linear_combination u0, by linear_combination u1⟩
  have part2 : ∀ Q : ℝ², Q ∈ L₁ → Q ∈ L₂ →
      Q ∈ L₃ ∧
      (a₂ + b₂ + c₂) * ((C 0 - B₀ 0) * (Q 1 - B₀ 1) - (C 1 - B₀ 1) * (Q 0 - B₀ 0)) = a₂ * Δ ∧
      (a₂ + b₂ + c₂) * ((A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0)) = b₂ * Δ ∧
      (a₂ + b₂ + c₂) * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) = c₂ * Δ := by
    intro Q hQ1 hQ2
    obtain ⟨k0, k1⟩ := key Q hQ1 hQ2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hQ : Q = AffineMap.lineMap C (AffineMap.lineMap A B₀ (b₂ / (a₂ + b₂)))
          ((a₂ + b₂) / (a₂ + b₂ + c₂)) := by
        apply ext2
        · simp only [comp]
          field_simp
          linear_combination k0
        · simp only [comp]
          field_simp
          linear_combination k1
      rw [hQ]
      exact AffineMap.lineMap_mem _ hC3 hD3
    · linear_combination (C 0 - B₀ 0) * k1 - (C 1 - B₀ 1) * k0 - a₂ * eΔ
    · linear_combination (A 0 - C 0) * k1 - (A 1 - C 1) * k0 - b₂ * eΔ
    · linear_combination (B₀ 0 - A 0) * k1 - (B₀ 1 - A 1) * k0 - c₂ * eΔ
  refine ⟨?_, part2, ?_⟩
  · set K := AffineMap.lineMap A (AffineMap.lineMap B₀ C (c₂ / (b₂ + c₂)))
      ((b₂ + c₂) / (a₂ + b₂ + c₂)) with hK
    have hK1 : K ∈ L₁ := AffineMap.lineMap_mem _ hA1 hD1
    have hK2 : K ∈ L₂ := by
      have : K = AffineMap.lineMap B₀ (AffineMap.lineMap C A (a₂ / (c₂ + a₂)))
          ((c₂ + a₂) / (a₂ + b₂ + c₂)) := by
        rw [hK]
        ext i
        fin_cases i
        · simp only [comp]
          field_simp
          ring
        · simp only [comp]
          field_simp
          ring
      rw [this]
      exact AffineMap.lineMap_mem _ hB2 hD2
    exact ⟨K, hK1, hK2, (part2 K hK1 hK2).1⟩
  · intro P
    have hsum : ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) +
        ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) +
        ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) = Δ := by
      rw [eΔ]; ring
    rw [← hsum]
    generalize (C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0) = x
    generalize (A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0) = y
    generalize (B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0) = z
    nlinarith [mul_nonneg hc.le (sq_nonneg (b₂ * x - a₂ * y)),
      mul_nonneg hb.le (sq_nonneg (c₂ * x - a₂ * z)),
      mul_nonneg ha.le (sq_nonneg (c₂ * y - b₂ * z))]

