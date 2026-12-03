import OMAStatements.S_mo_135946

theorem OMA.solution : type_of% @OMA.S_mo_135946.main := by
  intro f g hf hg
  set F : ℝ → ℝ := fun x => f x - x ^ 2 / 2 with hF
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F (g x - x) (Set.Icc 0 1) x := by
    intro x hx
    have h2 : HasDerivWithinAt (fun x : ℝ => x ^ 2 / 2) x (Set.Icc 0 1) x := by
      have := (hasDerivAt_pow 2 x).div_const 2
      simpa using this.hasDerivWithinAt
    exact (hf x hx).sub h2
  have hoc := Set.OrdConnected.image_hasDerivWithinAt (f := F) (f' := fun x => g x - x)
    Set.ordConnected_Icc hd
  have h0 : g 0 - 0 ∈ (fun x => g x - x) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_refl _, zero_le_one⟩, rfl⟩
  have h1 : g 1 - 1 ∈ (fun x => g x - x) '' Set.Icc (0 : ℝ) 1 :=
    ⟨1, ⟨zero_le_one, le_refl _⟩, rfl⟩
  have g0 := hg 0 ⟨le_refl _, zero_le_one⟩
  have g1 := hg 1 ⟨zero_le_one, le_refl _⟩
  have hmem : (0 : ℝ) ∈ (fun x => g x - x) '' Set.Icc (0 : ℝ) 1 :=
    hoc.out h1 h0 ⟨by linarith [g1.2], by linarith [g0.1]⟩
  obtain ⟨c, hc, hc0⟩ := hmem
  exact ⟨c, hc, by simpa [sub_eq_zero] using hc0⟩
