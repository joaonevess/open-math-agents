import OMAReductions.R_Erdos101_erdos_101_R54

open EuclideanGeometry

namespace A9E101

theorem coord (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = p i + t * (q i - p i) := by
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
    PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end A9E101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R54.H1 := by
  intro S B hB L hL p₀ p₁ p₂ p₃ r₁ r₂ hne hr h0 h3 e1 e2
  subst e1 e2
  have hd : 0 < (p₃ 0 - p₀ 0) ^ 2 + (p₃ 1 - p₀ 1) ^ 2 := by
    by_contra hle
    apply hne
    have h0' : p₃ 0 - p₀ 0 = 0 := by
      nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    have h1' : p₃ 1 - p₀ 1 = 0 := by
      nlinarith [sq_nonneg (p₃ 0 - p₀ 0), sq_nonneg (p₃ 1 - p₀ 1)]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      linarith
  have hr2 : 0 < (r₁ - r₂) ^ 2 := by
    have : r₁ - r₂ ≠ 0 := by linarith
    positivity
  dsimp only
  refine ⟨AffineMap.lineMap_mem _ h0 h3, ?_, ?_, ?_, ?_⟩
  · simp only [A9E101.coord]
    ring
  · simp only [A9E101.coord]
    ring
  · simp only [A9E101.coord]
    ring
  · intro Q
    refine ⟨by simp only [A9E101.coord]; ring, ?_⟩
    simp only [A9E101.coord]
    nlinarith [mul_pos hr2 hd, mul_nonneg (sq_nonneg (r₁ + r₂ - 1)) hd.le]
