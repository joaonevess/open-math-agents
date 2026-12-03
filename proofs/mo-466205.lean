import OMAStatements.S_mo_466205

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (fun n : ℤ => (n : ℝ)), ?_, ?_⟩
  · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun h => hne (by rw [h])
    have h1 : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
      exact_mod_cast this
    simpa using h1
  · intro x
    exact ⟨_, ⟨round x, rfl⟩, abs_sub_round x⟩
