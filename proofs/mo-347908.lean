import OMAStatements.S_mo_347908

theorem OMA.solution : type_of% @OMA.S_mo_347908.main := by
  intro K L _ _ _ _ _ _ _ n f α perm g _ _ _ _ hperm y S
  classical
  have hS : ∀ z : L, z ∈ S ↔ z ∈ (ConjRootClass.mk K y).carrier := by
    intro z
    rw [ConjRootClass.mem_carrier, ConjRootClass.mk_eq_mk]
    have h1 : IsConjRoot K z y ↔ minpoly K z = minpoly K y := Iff.rfl
    rw [h1, Normal.minpoly_eq_iff_mem_orbit, MulAction.mem_orbit_iff]
    have h2 : ∀ σ : L ≃ₐ[K] L, MvPolynomial.aeval (fun i => α (perm σ i)) g = σ y := by
      intro σ
      have : (fun i => α (perm σ i)) = fun i => σ (α i) := by
        funext i
        exact (hperm σ i).symm
      rw [this]
      exact (MvPolynomial.comp_aeval_apply (f := ⇑α) (σ : L →ₐ[K] L) g).symm
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, h2]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, rfl⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, rfl⟩
  have hset : (ConjRootClass.mk K y).carrier = (S : Set L) := by
    ext z
    rw [← hS z]
    rfl
  have hfin : Fintype (ConjRootClass.mk K y).carrier := by
    rw [hset]
    exact Finset.fintypeCoeSort S
  have hprod := ConjRootClass.minpoly.map_eq_prod (ConjRootClass.mk K y)
  have htf : (ConjRootClass.mk K y).carrier.toFinset = S := by
    ext z
    rw [Set.mem_toFinset, hS z]
  rw [htf, ConjRootClass.minpoly_mk] at hprod
  exact ⟨hprod, fun P hP =>
    Polynomial.map_injective _ (algebraMap K L).injective (hP.trans hprod.symm)⟩
