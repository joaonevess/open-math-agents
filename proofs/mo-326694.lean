import OMAStatements.S_mo_326694

theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hd A
  have hAdef : A = ContinuousLinearMap.id ℝ E + (OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.comp B := rfl
  have hinner : ∀ x y, inner ℝ (A x) y = inner ℝ x y + B x y := by
    intro x y
    rw [hAdef]
    simp [OMA.S_mo_326694.energyRiesz, inner_add_left]
    exact InnerProductSpace.toDual_symm_apply
  refine ⟨?_, ?_, hinner, ?_⟩
  · have h1 := ((OMA.S_mo_326694.energyRiesz E).symm.hasFDerivAt (x := fderiv ℝ f u)).comp u hd
    have h2 : ((OMA.S_mo_326694.energyRiesz E).symm : StrongDual ℝ E →L[ℝ] E).comp
        ((OMA.S_mo_326694.energyRiesz E).toContinuousLinearMap + B) = A := by
      rw [hAdef]
      ext x
      simp
    rw [h2] at h1
    exact h1
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    have h1 := hinner x y
    have h2 := hinner y x
    have e : inner ℝ x (A y) = inner ℝ (A y) x := real_inner_comm _ _
    have e2 : inner ℝ y x = inner ℝ x y := real_inner_comm _ _
    show inner ℝ (A x) y = inner ℝ x (A y)
    rw [h1, e, h2, e2, hB x y]
  · intro F _ _ _ J M hJM
    rw [hAdef]
    ext x
    apply ext_inner_right ℝ
    intro y
    have := hinner x y
    rw [hAdef] at this
    rw [this, hJM x y]
    simp [ContinuousLinearMap.adjoint_inner_left, inner_add_left]
