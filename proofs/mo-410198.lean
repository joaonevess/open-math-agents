import OMAStatements.S_mo_410198

namespace ZetaAux

def F (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) := !₂[v 0 * v 1, v 0 * v 2]

theorem F_zero (v : EuclideanSpace ℝ (Fin 3)) : F v 0 = v 0 * v 1 := by simp [F]

theorem F_one (v : EuclideanSpace ℝ (Fin 3)) : F v 1 = v 0 * v 2 := by simp [F]

theorem F_affine (j : Fin 3) (u v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ i : Fin 3, i ≠ j → u i = v i) (t : ℝ) :
    F ((1 - t) • u + t • v) = (1 - t) • F u + t • F v := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, F_zero, smul_eq_mul]
    rcases hj with rfl | rfl | rfl
    · rw [← h 1 (by decide)]; ring
    · rw [← h 0 (by decide)]; ring
    · rw [← h 0 (by decide), ← h 1 (by decide)]; ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, F_one, smul_eq_mul]
    rcases hj with rfl | rfl | rfl
    · rw [← h 2 (by decide)]; ring
    · rw [← h 0 (by decide), ← h 2 (by decide)]; ring
    · rw [← h 0 (by decide)]; ring

theorem F_range : Set.range F = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  by_cases hy : y 0 = 0
  · refine ⟨!₂[y 1, 0, 1], ?_⟩
    ext k
    fin_cases k
    · simp [F, hy]
    · simp [F]
  · refine ⟨!₂[y 0, 1, y 1 / y 0], ?_⟩
    ext k
    fin_cases k
    · simp [F]
    · simp [F]
      field_simp

theorem F_not_open : ¬ ∃ ε : ℝ, 0 < ε ∧
    Metric.ball (F !₂[(0:ℝ), 1, 0]) ε ⊆ Set.image F (Metric.ball !₂[(0:ℝ), 1, 0] (1 / 2)) := by
  rintro ⟨ε, hε, hsub⟩
  have hF0 : F !₂[(0:ℝ), 1, 0] = 0 := by
    ext k
    fin_cases k <;> simp [F]
  have hy : (!₂[(0:ℝ), ε / 2] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (F !₂[(0:ℝ), 1, 0]) ε := by
    rw [Metric.mem_ball, hF0, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs]
    simp
    rw [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith)]
    linarith
  obtain ⟨v, hv, hfv⟩ := hsub hy
  have e0 : v 0 * v 1 = 0 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hfv
    simpa [F] using this
  have e1 : v 0 * v 2 = ε / 2 := by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hfv
    simpa [F] using this
  have hv1 : |v 1 - 1| < 1 / 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hv
    have := PiLp.norm_apply_le (v - !₂[(0:ℝ), 1, 0]) 1
    simp at this
    linarith
  have hv1' : 0 < v 1 := by
    have := (abs_lt.1 hv1).1
    linarith
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.1 e0 with h | h
    · exact h
    · exact absurd h hv1'.ne'
  rw [hv0] at e1
  linarith

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_410198.main := by
  refine ⟨2, 3, by norm_num, ZetaAux.F, ?_, !₂[(0:ℝ), 1, 0], ?_, 1 / 2, by norm_num, ?_⟩
  · intro j u v h t
    exact ZetaAux.F_affine j u v h t
  · rw [ZetaAux.F_range, frontier_univ]
    simp
  · exact ZetaAux.F_not_open
