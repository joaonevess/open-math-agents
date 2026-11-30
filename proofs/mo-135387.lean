import OMAStatements.S_mo_135387

theorem OMA.solution : type_of% @OMA.S_mo_135387.main := by
  intro U V hU hV
  subst hU hV
  have hM : (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 2, 1] = !![5, 2; 2, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hM, ?_⟩
  rw [hM]
  have key : ∀ n : ℕ, ∃ a b c d : ℤ,
      (!![5, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ (n + 1) = !![(a : ℂ), b; c, d] ∧
        5 ≤ a ∧ 1 ≤ d ∧ 0 ≤ b ∧ 0 ≤ c := by
    intro n
    induction n with
    | zero => exact ⟨5, 2, 2, 1, by simp, by norm_num, by norm_num, by norm_num, by norm_num⟩
    | succ n ih =>
      obtain ⟨a, b, c, d, h, ha, hd, hb, hc⟩ := ih
      refine ⟨5 * a + 2 * b, 2 * a + b, 5 * c + 2 * d, 2 * c + d, ?_, by omega, by omega,
        by omega, by omega⟩
      rw [pow_succ, h]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  intro k hk hnil
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, b, c, d, h, ha, hd, hb, hc⟩ := key n
  rw [h] at hnil
  have h0 := (Matrix.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [Matrix.trace_fin_two] at h0
  simp at h0
  have h2 : ((a + d : ℤ) : ℂ) = 2 := by
    push_cast
    linear_combination h0
  have h3 : a + d = 2 := by exact_mod_cast h2
  omega
