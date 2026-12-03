import OMAStatements.S_mo_139028

open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_139028.main := by
  refine ⟨?_, ?_⟩
  · intro B A _ _ _ _ m n M h
    ext i j
    have key : ∀ a : A, (∀ p : PrimeSpectrum B,
        (includeRight : A →ₐ[B] p.asIdeal.Fiber A) a = 0) → a = 0 := by
      intro a ha
      refine IsReduced.eq_zero a ((nilpotent_iff_mem_prime).2 ?_)
      intro q hq
      let p : PrimeSpectrum B := ⟨q.comap (algebraMap B A), inferInstance⟩
      let f : p.asIdeal.ResidueField →ₐ[B] q.ResidueField :=
        Ideal.ResidueField.mapₐ p.asIdeal q (Algebra.ofId B A) rfl
      let g : A →ₐ[B] q.ResidueField := IsScalarTower.toAlgHom B A q.ResidueField
      let φ : p.asIdeal.Fiber A →ₐ[B] q.ResidueField :=
        Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)
      have h1 := congrArg φ (ha p)
      simp [φ, g] at h1
      exact h1
    have := key (M i j) (fun p => by
      have := congrFun (congrFun (h p) i) j
      simpa using this)
    simpa using this
  · refine ⟨DualNumber.eps, ?_, ?_⟩
    · intro h
      have := congrArg TrivSqZeroExt.snd h
      rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at this
      exact one_ne_zero this
    intro p
    have hε : (DualNumber.eps : DualNumber ℚ) ∈ p.asIdeal := by
      apply p.isPrime.mem_of_pow_mem 2
      rw [pow_two, DualNumber.eps_mul_eps]
      exact p.asIdeal.zero_mem
    have h0 : algebraMap (DualNumber ℚ) p.asIdeal.ResidueField DualNumber.eps = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr hε
    have e : (1 : p.asIdeal.ResidueField) ⊗ₜ[DualNumber ℚ] (DualNumber.eps : DualNumber ℚ)
        = ((DualNumber.eps : DualNumber ℚ) • (1 : p.asIdeal.ResidueField)) ⊗ₜ[DualNumber ℚ] (1 : DualNumber ℚ) := by
      calc (1 : p.asIdeal.ResidueField) ⊗ₜ[DualNumber ℚ] (DualNumber.eps : DualNumber ℚ)
          = (1 : p.asIdeal.ResidueField) ⊗ₜ[DualNumber ℚ]
              ((DualNumber.eps : DualNumber ℚ) • (1 : DualNumber ℚ)) := by rw [smul_eq_mul, mul_one]
        _ = (DualNumber.eps : DualNumber ℚ) •
              ((1 : p.asIdeal.ResidueField) ⊗ₜ[DualNumber ℚ] (1 : DualNumber ℚ)) :=
            TensorProduct.tmul_smul _ _ _
        _ = _ := TensorProduct.smul_tmul' _ _ _
    rw [includeRight_apply, e, ← Algebra.algebraMap_eq_smul_one, h0, TensorProduct.zero_tmul]

