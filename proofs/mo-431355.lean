import OMAStatements.S_mo_431355

theorem OMA.solution : type_of% @OMA.S_mo_431355.main := by
  intro nodes ω hω f hf target
  have hne : ∀ x ∈ nodes, Complex.I * (ω : ℂ) - (x : ℂ) ≠ 0 := by
    intro x _ h
    have := congrArg Complex.im h
    simp at this
    exact hω this
  set Q : ℂ → ℂ := fun z => ∏ x ∈ nodes, (z - (x : ℂ)) with hQ
  have hQ0 : Q (Complex.I * (ω : ℂ)) ≠ 0 := by
    simp only [hQ]
    exact Finset.prod_ne_zero_iff.2 hne
  have hQd : Differentiable ℂ Q := by
    have h := Differentiable.finsetProd (𝕜 := ℂ) (u := nodes) (f := fun (x : ℝ) (z : ℂ) => z - (x : ℂ))
      (fun x _ => differentiable_id.sub_const (x : ℂ))
    have e : Q = ∏ x ∈ nodes, (fun (z : ℂ) => z - (x : ℂ)) := by
      funext z; simp [hQ, Finset.prod_apply]
    rw [e]; exact h
  refine ⟨fun z => f z + (target - f (Complex.I * ω)) / Q (Complex.I * ω) * Q z, ?_, ?_, ?_⟩
  · exact hf.add ((differentiable_const _).mul hQd)
  · intro x hx
    have : Q (x : ℂ) = 0 := Finset.prod_eq_zero hx (by simp)
    simp [this]
  · show f (Complex.I * ω) + (target - f (Complex.I * ω)) / Q (Complex.I * ω) * Q (Complex.I * ω) = target
    field_simp
    ring
