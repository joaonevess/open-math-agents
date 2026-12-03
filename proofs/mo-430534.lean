import OMAStatements.S_mo_430534

open OMA.S_mo_430534 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_430534.main := by
  have tri : ∀ i j : Fin 2, j < i → (1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := by
    intro i j hij
    exact Matrix.one_apply_ne hij.ne'
  have o1 : objective (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 1 = 8 := by
    simp [objective, Fin.sum_univ_two]; norm_num
  have o2 : objective (-1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (-1) = 0 := by
    simp [objective, Fin.sum_univ_two]
  refine ⟨1, 1, by simp, by simp, ?_⟩
  intro f
  by_cases h : f 1 1 = 8
  · refine ⟨-1, 1, 1, -1, ⟨by simp, by simp, fun i j hij => ⟨tri i j hij, tri i j hij⟩,
      by simp, by simp⟩, ?_⟩
    rw [o2, h]; norm_num
  · refine ⟨1, 1, 1, 1, ⟨by simp, by simp, fun i j hij => ⟨tri i j hij, tri i j hij⟩,
      by simp, by simp⟩, ?_⟩
    rw [o1]; exact fun e => h e.symm
