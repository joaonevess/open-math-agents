import OMAStatements.S_mo_470992

theorem OMA.solution : type_of% @OMA.S_mo_470992.main := by
  refine ⟨![true, false, false], id, CompleteLatticeHom.setPreimage ![true, true, false],
    ?_, Function.surjective_id, ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  · apply Set.preimage_injective.mpr
    intro b
    cases b
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨k, hk, h⟩
    have h1 := h {true}
    have e1 : (CompleteLatticeHom.setPreimage ![true, true, false]) {true}
        = ({0} : Set (Fin 3)) ⊔ {1} := by
      have e : (CompleteLatticeHom.setPreimage ![true, true, false]) {true}
          = (![true, true, false] : Fin 3 → Bool) ⁻¹' {true} := rfl
      rw [e]
      ext x
      fin_cases x <;> simp
    have e2 : ((![true, false, false] : Fin 3 → Bool) ∘ (id : Fin 3 → Fin 3)) ⁻¹' {true}
        = ({0} : Set (Fin 3)) := by
      ext x
      fin_cases x <;> simp
    rw [e1, e2, map_sup] at h1
    have hb : ∀ x : Fin 3, k {x} ≠ ⊥ := by
      intro x hx
      have : k {x} = k ⊥ := by rw [hx, map_bot]
      have := hk this
      exact Set.singleton_ne_empty x this
    have hle0 : k {0} ≤ {0} := le_sup_left.trans h1.le
    have hle1 : k {1} ≤ {0} := le_sup_right.trans h1.le
    have eq0 : k {0} = {0} := by
      rcases Set.subset_singleton_iff_eq.mp hle0 with h | h
      · exact absurd h (hb 0)
      · exact h
    have eq1 : k {1} = {0} := by
      rcases Set.subset_singleton_iff_eq.mp hle1 with h | h
      · exact absurd h (hb 1)
      · exact h
    have h3 : k (({0} : Set (Fin 3)) ⊓ {1}) = k {0} ⊓ k {1} := map_inf k _ _
    have h4 : (({0} : Set (Fin 3)) ⊓ {1}) = ⊥ := by
      ext x
      fin_cases x <;> simp
    rw [h4, map_bot, eq0, eq1] at h3
    have : (0 : Fin 3) ∈ (⊥ : Set (Fin 3)) := by
      rw [h3]; simp
    exact this
