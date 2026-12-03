import OMAStatements.S_mo_420681

open Set MeasureTheory

theorem ZAux.sigma_meas {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)] {T : Set (Sigma β)} :
    MeasurableSet T ↔ ∀ a, MeasurableSet (Sigma.mk a ⁻¹' T) := by
  show MeasurableSet[⨅ a, (inferInstance : MeasurableSpace (β a)).map (Sigma.mk a)] T ↔ _
  rw [MeasurableSpace.measurableSet_iInf]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_420681.main := by
  intro s hs hdisj hcover
  let f : (Σ i, s i) → ℝ := fun p => p.2.1
  have hinj : Function.Injective f := by
    rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
    simp only [f] at h
    subst h
    have : i = j := by
      by_contra hij
      exact (Set.disjoint_left.1 (hdisj hij)) hx hy
    subst this
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    have : x ∈ ⋃ i, s i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.1 this
    exact ⟨⟨i, x, hi⟩, rfl⟩
  let e0 : (Σ i, s i) ≃ ℝ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hmeas : Measurable e0 := by
    intro T hT
    rw [ZAux.sigma_meas]
    intro i
    exact measurable_subtype_coe hT
  have hmeas' : Measurable e0.symm := by
    intro T hT
    have : e0.symm ⁻¹' T = ⋃ i, (((↑) : s i → ℝ) '' ((fun x : s i => (⟨i, x⟩ : Σ i, s i)) ⁻¹' T)) := by
      ext x
      constructor
      · intro hx
        have hx2 : e0.symm x ∈ T := hx
        clear hx
        have hp : e0 (e0.symm x) = x := e0.apply_symm_apply x
        generalize e0.symm x = p at hx2 hp
        rcases p with ⟨i, y, hy⟩
        have hp' : y = x := hp
        subst hp'
        exact mem_iUnion.2 ⟨i, ⟨y, hy⟩, hx2, rfl⟩
      · intro hx
        obtain ⟨i, ⟨y, hy⟩, hT, rfl⟩ := mem_iUnion.1 hx
        show e0.symm (e0 ⟨i, ⟨y, hy⟩⟩) ∈ T
        rw [e0.symm_apply_apply]
        exact hT
    rw [this]
    exact MeasurableSet.iUnion fun i =>
      (hs i).subtype_image ((ZAux.sigma_meas.1 hT) i)
  exact ⟨⟨e0, hmeas, hmeas'⟩, continuous_sigma fun i => continuous_subtype_val⟩
