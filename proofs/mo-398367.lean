import OMAStatements.S_mo_398367

namespace ZetaAux

theorem exists_fin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Set E)
    [FiniteDimensional ℝ (Submodule.span ℝ s)] :
    ∃ (d : ℕ) (f : Fin d → E), (∀ i, f i ∈ s) ∧ Submodule.span ℝ (Set.range f) = Submodule.span ℝ s := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  exact ⟨_, f, h1, h2⟩

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_398367.main := by
  intro E _ _ X hX x₀ _ m hm
  obtain ⟨d, f, hfX, hfspan⟩ := ZetaAux.exists_fin (E := E)
    (Set.range fun x : X => x.1 - x₀.1)
  have hq : ∀ j, ∃ q : X, q.1 - x₀.1 = f j := fun j => hfX j
  choose q hq using hq
  let p : Fin (d + 3) → X := fun i => if h : i.val < d then q ⟨i.val, h⟩ else x₀
  refine ⟨d + 3, by omega, p, ?_⟩
  have hempty : {x : X | ∃ y : X, y ≠ x ∧ ∀ i, dist x (p i) = dist y (p i)} = ∅ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨y, hyx, hdist⟩
    have hsq : ∀ z : X, dist x z = dist y z → ‖x.1 - z.1‖ ^ 2 = ‖y.1 - z.1‖ ^ 2 := by
      intro z hz
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hz
      rw [hz]
    have hx0 := hsq x₀ (by simpa [p] using hdist ⟨d, by omega⟩)
    have hperp : ∀ j, inner ℝ (x.1 - y.1) (f j) = 0 := by
      intro j
      have hj := hsq (q j) (by simpa [p, j.isLt] using hdist ⟨j.val, by omega⟩)
      rw [← hq j]
      rw [norm_sub_sq_real, norm_sub_sq_real] at hj hx0
      have : inner ℝ (x.1 - y.1) (q j).1 - inner ℝ (x.1 - y.1) x₀.1 = 0 := by
        rw [inner_sub_left, inner_sub_left]
        linarith
      rw [inner_sub_right]
      exact this
    have hmem : x.1 - y.1 ∈ Submodule.span ℝ (Set.range f) := by
      rw [hfspan]
      have h1 : x.1 - x₀.1 ∈ Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1) :=
        Submodule.subset_span ⟨x, rfl⟩
      have h2 : y.1 - x₀.1 ∈ Submodule.span ℝ (Set.range fun x : X => x.1 - x₀.1) :=
        Submodule.subset_span ⟨y, rfl⟩
      have := Submodule.sub_mem _ h1 h2
      simpa using this
    have hK : Submodule.span ℝ (Set.range f) ≤ (ℝ ∙ (x.1 - y.1))ᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hperp j
    have h0 := hK hmem
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at h0
    have : x.1 - y.1 = 0 := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h0
      exact norm_eq_zero.1 this
    exact hyx (Subtype.ext (sub_eq_zero.1 this).symm)
  rw [hempty]
  exact MeasureTheory.OuterMeasure.empty m
