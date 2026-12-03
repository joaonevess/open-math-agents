import OMAStatements.S_mo_229786

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_229786.main := by
  intro Ω m0 μ _ 𝓕 f hf n ε
  have hsub : Submartingale (f ⊔ (0 : ℕ → Ω → ℝ)) 𝓕 μ := hf.submartingale.pos
  have hnn : (0 : ℕ → Ω → ℝ) ≤ f ⊔ (0 : ℕ → Ω → ℝ) := fun k ω => le_sup_right
  have hmax := MeasureTheory.maximal_ineq hsub hnn (ε := ε) n
  refine le_trans (mul_le_mul' le_rfl (measure_mono ?_)) hmax
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup'
    (Finset.nonempty_Icc.mpr (Nat.sub_le n 10)) (fun k => f k ω)
  have h1 : (ε : ℝ) ≤ f k ω := by
    have : OMA.S_mo_229786.windowMax f n ω = f k ω := hk'
    rw [← this]; exact hω
  exact Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
    (le_trans h1 le_sup_left)
