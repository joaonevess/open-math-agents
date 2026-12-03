import OMAStatements.S_mo_14253

open OMA.S_mo_14253 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  let f : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := ![!![0, 1; 1, 0], !![1, 0; 0, 0]]
  have hrel : ∀ a b : FreeMonoid (Fin 2), rels a b → FreeMonoid.lift f a = FreeMonoid.lift f b := by
    intro a b h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [map_mul, FreeMonoid.lift_eval_of, map_one]
      decide
    · simp only [map_mul, FreeMonoid.lift_eval_of]
      decide
  let φ : M →* Matrix (Fin 2) (Fin 2) ℤ := PresentedMonoid.lift f hrel
  have h1 : φ g1 = !![0, 1; 1, 0] := rfl
  have h2 : φ g2 = !![1, 0; 0, 0] := rfl
  let m : Fin 5 → M := ![1, g1, g2, g1 * g2, g2 * g1]
  have hm : Function.Injective (φ ∘ m) := by
    have e : ∀ i, (φ ∘ m) i = ![(1 : Matrix (Fin 2) (Fin 2) ℤ), !![0, 1; 1, 0], !![1, 0; 0, 0],
        !![0, 1; 1, 0] * !![1, 0; 0, 0], !![1, 0; 0, 0] * !![0, 1; 1, 0]] i := by
      intro i
      fin_cases i <;> simp [m, h1, h2]
    intro i j h
    rw [e, e] at h
    revert h
    revert i j
    decide
  have hm' : Function.Injective m := Function.Injective.of_comp hm
  let v : Fin 5 → MonoidAlgebra ℝ M := fun i => MonoidAlgebra.single (m i) 1
  have hv : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (MonoidAlgebra.coeffLinearEquiv ℝ : MonoidAlgebra ℝ M ≃ₗ[ℝ] M →₀ ℝ).toLinearMap ?_
    exact (Finsupp.linearIndependent_single_one ℝ M).comp m hm'
  classical
  have hspan : Submodule.span ℝ (↑({1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3} :
      Finset (MonoidAlgebra ℝ M)) : Set (MonoidAlgebra ℝ M)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, rfl⟩ := hg3 r
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> apply Submodule.smul_mem <;>
      apply Submodule.subset_span <;> simp
  have h5 := linearIndependent_le_span_finset v hv _ hspan
  have hcard : ({1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3} :
      Finset (MonoidAlgebra ℝ M)).card ≤ 4 := Finset.card_le_four
  rw [Cardinal.mk_fin] at h5
  have : 5 ≤ ({1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3} :
      Finset (MonoidAlgebra ℝ M)).card := by exact_mod_cast h5
  omega

