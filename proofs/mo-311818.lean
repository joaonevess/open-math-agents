import OMAStatements.S_mo_311818

theorem OMA.solution : type_of% @OMA.S_mo_311818.main := by
  intro G L _ _ _ d hd ρ b hb
  classical
  let K : Submodule ℂ (EuclideanSpace ℂ (G × G)) :=
    Submodule.span ℂ (Set.image (fun p => b p) {p | p.1.1 = p.2.1})
  refine ⟨(K.starProjection : EuclideanSpace ℂ (G × G) →ₗ[ℂ] EuclideanSpace ℂ (G × G)), ?_, ?_, ?_⟩
  · exact Submodule.isSymmetricProjection_starProjection K
  · exact Submodule.range_starProjection K
  · intro μ ν i j k l hμν
    have hmem : b (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩) ∈ Kᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨q, hq, rfl⟩ := hx
        refine b.orthonormal.inner_eq_zero ?_
        intro h
        apply hμν
        have := hq
        change q.1.1 = q.2.1 at this
        rw [h] at this
        exact this
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have hker : b (⟨μ, (i, j)⟩, ⟨ν, (k, l)⟩) ∈ LinearMap.ker (K.starProjection : EuclideanSpace ℂ (G × G) →ₗ[ℂ] EuclideanSpace ℂ (G × G)) := by
      have := Submodule.ker_starProjection K
      rw [← this] at hmem
      exact hmem
    exact hker
