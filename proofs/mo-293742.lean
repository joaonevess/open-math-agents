import OMAStatements.S_mo_293742

theorem OMA.solution : type_of% @OMA.S_mo_293742.main := by
  intro h
  have hr : OMA.S_mo_293742.rho 3 = 1 := by
    have h3 : (3:ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [OMA.S_mo_293742.rho, h3]
  have h3 := h 3 1 (by norm_num)
  simp only at h3
  have c1 : Continuous fun p : {x : Fin 3 → ℝ // OMA.S_mo_293742.form 1 x x = 1} => p.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  have c2 : Continuous fun p : {x : Fin 3 → ℝ // OMA.S_mo_293742.form 1 x x = 1} => p.1 2 :=
    (continuous_apply 2).comp continuous_subtype_val
  let W : ContinuousMap {x : Fin 3 → ℝ // OMA.S_mo_293742.form 1 x x = 1} (Fin 3 → ℝ) :=
    ⟨fun p => ![0, -(p.1 2), p.1 1], by
      refine continuous_pi (fun i => ?_)
      fin_cases i
      · exact continuous_const
      · exact c2.neg
      · exact c1⟩
  have hW : ∀ p, W p = ![0, -(p.1 2), p.1 1] := fun p => rfl
  apply h3
  refine ⟨fun _ => W, ?_, ?_⟩
  · rintro ⟨x, hx⟩ i
    show OMA.S_mo_293742.form 1 x ![0, -(x 2), x 1] = 0
    simp only [OMA.S_mo_293742.form, Fin.sum_univ_three]
    simp
    ring
  · intro p
    have : Unique (Fin (OMA.S_mo_293742.rho 3)) := by
      rw [hr]; infer_instance
    rw [linearIndependent_unique_iff]
    intro h0
    have hp := p.2
    have h1 := congrFun h0 1
    have h2 := congrFun h0 2
    simp [hW] at h1 h2
    simp [OMA.S_mo_293742.form, Fin.sum_univ_three, h1, h2] at hp
    nlinarith [sq_nonneg (p.1 0)]
