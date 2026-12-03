import OMAStatements.S_mo_42981

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ htor r hr hanti htrans hinv a b hab
  obtain ⟨g, rfl⟩ : ∃ g : G, g * a = b := ⟨b * a⁻¹, by simp⟩
  have key : ∀ k : ℕ, r (g ^ k * a) (g ^ (k + 1) * a) := by
    intro k
    have h := hinv (g ^ k) a (g * a) hab
    rwa [← mul_assoc, ← pow_succ] at h
  have chain : ∀ k : ℕ, r (g * a) (g ^ (k + 1) * a) := by
    intro k
    induction k with
    | zero => simpa using hr (g * a)
    | succ k ih => exact htrans _ _ _ ih (key (k + 1))
  obtain ⟨n, hn, hgn⟩ := (isOfFinOrder_iff_pow_eq_one.mp (htor g))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2 := chain m
  rw [hgn, one_mul] at h2
  exact hanti _ _ hab h2
